import ABCFormal.ProfileBox
import ABCFormal.ProfileBalance

/-! The prepared resolvent restricted to the free well. The numerator
is the spatial integral of the matched Green kernel, with its two
arguments ordered before projection. -/
noncomputable section
namespace ABCFormal.ProfileBox
open Set Filter Complex MeasureTheory
open scoped Topology Interval

def regularPart (a x : ℝ) (p : ℂ) := ∫ y : ℝ in (0:ℝ)..a,
  mode p (min x y) * Complex.cos (p*(max x y:ℝ)) * (box a y:ℂ)
def green (a x : ℝ) (F H : ℂ → ℂ) (p : ℂ) := (∫ y : ℝ in (0:ℝ)..a,
  mode p (min x y) * (F p*Complex.cos (p*(max x y:ℝ))+H p*mode p (max x y)) *
    (box a y:ℂ))/F p

private theorem continuous_slice (m : ℂ → ℝ → ℂ)
    (hm : Continuous (fun t : ℂ × ℝ => m t.1 t.2)) (p : ℂ) : Continuous (m p) :=
  hm.comp (show Continuous (fun y : ℝ => (p, y)) from continuous_const.prodMk continuous_id)

private theorem ordered_integral_split (a x : ℝ) (m c b : ℝ → ℂ) (A B : ℂ)
    (hm : Continuous m) (hc : Continuous c) (hb : Continuous b) :
    (∫ y : ℝ in (0:ℝ)..a, m (min x y) * (A * c (max x y) + B * m (max x y)) * b y) =
      A * (∫ y : ℝ in (0:ℝ)..a, m (min x y) * c (max x y) * b y) +
      B * m x * (∫ y : ℝ in (0:ℝ)..a, m y * b y) := by
  let f := fun y : ℝ => m (min x y) * c (max x y) * b y
  let g := fun y : ℝ => m y * b y
  have hf : Continuous f :=
    ((hm.comp (continuous_const.min continuous_id)).mul
      (hc.comp (continuous_const.max continuous_id))).mul hb
  have hg : Continuous g := hm.mul hb
  have swap (y : ℝ) : m (min x y) * m (max x y) = m x * m y := by
    rcases le_total x y with h | h <;>
      simp [h, mul_comm]
  calc
    _ = ∫ y : ℝ in (0:ℝ)..a, A * f y + (B * m x) * g y := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only [f, g]
      linear_combination B * b y * swap y
    _ = (∫ y : ℝ in (0:ℝ)..a, A * f y) + ∫ y : ℝ in (0:ℝ)..a, (B * m x) * g y :=
      intervalIntegral.integral_add ((hf.intervalIntegrable 0 a).const_mul A)
        ((hg.intervalIntegrable 0 a).const_mul (B * m x))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul A f, intervalIntegral.integral_const_mul (B * m x) g]

set_option maxHeartbeats 1000000 in
theorem green_split (a x : ℝ) (F H : ℂ → ℂ) (p : ℂ) :
    green a x F H p =
      (F p*regularPart a x p + H p*mode p x*overlap a p)/F p := by
  have hm := continuous_slice mode mode_joint p
  have hc : Continuous (fun y : ℝ => Complex.cos (p * (y : ℂ))) :=
    Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)
  have hb : Continuous (fun y : ℝ => (box a y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_box a)
  have split := ordered_integral_split a x (mode p)
    (fun y : ℝ => Complex.cos (p * (y : ℂ))) (fun y : ℝ => (box a y : ℂ))
    (F p) (H p) hm hc hb
  unfold green regularPart overlap
  exact congrArg (fun z : ℂ => z / F p) split

def factor (p H Fp : ℂ) := -(2*p)*H/Fp

/-- L² norm of the residue and the fixed threshold-to-pole overlap ratio. -/
theorem boxed_limits {a : ℝ} (ha : 0<a) {p H Fp : ℝ → ℂ}
    (hk : Tendsto p atTop (𝓝 (freq a:ℂ)))
    (hh : Tendsto H atTop (𝓝 1))
    (hd : Tendsto Fp atTop (𝓝 (-(a:ℂ)/(freq a:ℂ)))) :
    Tendsto (fun q => ‖factor (p q) (H q) (Fp q)‖ * size a (p q) * ‖overlap a (p q)‖)
      atTop (𝓝 1) ∧
    Tendsto (fun q => ‖factor (p q) (H q) (Fp q)‖ * size a (p q))
      atTop (𝓝 (scale a)) ∧
    Tendsto (fun q => ‖overlap a (p q)‖/‖overlap a 0‖)
      atTop (𝓝 ((1/scale a)/‖overlap a 0‖)) := by
  have hs := scale_pos ha
  have hω := freq_pos ha
  have hh' : -(a:ℂ)/(freq a:ℂ)≠0 := div_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr ha.ne'))
    (ofReal_ne_zero.mpr hω.ne')
  have hfac : Tendsto (fun q => factor (p q) (H q) (Fp q)) atTop (𝓝 ((scale a)^2:ℝ)) := by
    have h := (((hk.const_mul 2).neg.mul hh).div hd hh')
    have he : scale a^2 = 2*(freq a)^2/a := by
      simp only [scale,mul_pow,Real.sq_sqrt (by positivity : 0≤2/a)]
      ring
    have hl : -(2 * (freq a : ℂ)) * 1 / (-(a : ℂ) / (freq a : ℂ)) = ↑((scale a)^2) := by
      rw [he]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ha.ne', Complex.ofReal_ne_zero.mpr hω.ne']
    rw [← hl]
    simpa only [factor, Pi.div_def] using! h
  have hsize := (continuous_size a).continuousAt.tendsto.comp hk
  have hobs := ((continuous_overlap a).continuousAt.tendsto.comp hk).norm
  rw [size_at_frequency ha] at hsize
  rw [overlap_at_frequency ha,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hs)] at hobs
  have hf := hfac.norm
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hf
  have hpre := hf.mul hsize
  rw [show scale a^2*(1/scale a)=scale a by field_simp [hs.ne'] ] at hpre
  exact ⟨by simpa [hs.ne'] using hpre.mul hobs,hpre,hobs.div_const _⟩
end ABCFormal.ProfileBox
