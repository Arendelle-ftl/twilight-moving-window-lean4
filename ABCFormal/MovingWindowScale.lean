import ABCFormal.ProfileModel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform suppression of the horizontal Fourier ray on the moving
twilight window. The constants 8 and 12 belong to X = Γt. -/
noncomputable section
namespace ABCFormal.MovingWindow
open Set Filter Real ABCFormal.ProfileModel ABCFormal.ProfileBox
open scoped Topology

def InWindow (B : Barrier) (P : ℝ→ℂ) (q t : ℝ) : Prop :=
  8*B.action q ≤ Barrier.Gamma P q*t ∧ Barrier.Gamma P q*t ≤ 12*B.action q

theorem width_pos_eventually (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) :
    ∀ᶠ q in atTop, 0 < Barrier.Gamma P q := by
  have hp := freq_pos B.well_pos
  have ha := B.well_pos
  have hw : 0 < 4*(freq B.a)^3/B.a := by positivity
  filter_upwards [hP.width.eventually (lt_mem_nhds hw)] with q hq
  exact pos_of_mul_pos_right hq (sq_nonneg _)

theorem window_pos_eventually (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) :
    ∀ᶠ q in atTop, ∀ t, InWindow B P q t → 0<t := by
  filter_upwards [width_pos_eventually B hP,B.action_top.eventually_gt_atTop 0] with q hq hs t ht
  have hpos : 0<Barrier.Gamma P q*t := (mul_pos (by norm_num) hs).trans_le ht.1
  exact (mul_pos_iff_of_pos_left hq).mp hpos

/-- An L¹ bound C K^8 on the bottom line implies that its Fourier
contribution is uniformly little-o of K^(-2) t^(-3/2). -/
theorem horizontal_scale (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) (C : ℝ) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ t, InWindow B P q t →
      C*B.K q^10*t^(3/2:ℝ)*exp (-2*(Barrier.Gamma P q*t)) < ε := by
  intro ε hε
  let w := 4*(freq B.a)^3/B.a
  have hp := freq_pos B.well_pos
  have ha := B.well_pos
  have hw : 0<w := by dsimp [w]; positivity
  let A := 24 / w
  have hA : 0<A := div_pos (by norm_num) hw
  have hu : Tendsto (fun q => ((abs C)*A^2)*(B.action q^2*exp (-B.action q))) atTop (𝓝 0) := by
    have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 zero_lt_one).comp B.action_top
    simpa [Function.comp_def] using H.const_mul ((abs C)*A^2)
  have hγzero : Tendsto (Barrier.Gamma P) atTop (𝓝 0) := by
    change Tendsto (fun q => -2 * ((P q)^2).im) atTop (𝓝 0)
    have H := ((Complex.continuous_im.tendsto _).comp (hP.near.pow 2)).const_mul (-2:ℝ)
    simpa only [Function.comp_apply,←Complex.ofReal_pow,Complex.ofReal_im,mul_zero] using H
  filter_upwards [B.action_top.eventually_gt_atTop 1,B.K_top.eventually_gt_atTop 1,
    B.log_transfer.eventually_lt_const (by norm_num : (1:ℝ)<15/14),
    hP.width.eventually (lt_mem_nhds (show w/2<w by linarith)),
    hu.eventually_lt_const hε,window_pos_eventually B hP,hγzero.eventually_lt_const zero_lt_one] with q hS hK hlog hγ hsmall hpos hγ1
  intro t ht
  let S := B.action q
  let K := B.K q
  let γ := Barrier.Gamma P q
  have hs : 1<S := hS
  have hk : 1<K := hK
  have hk0 : 0<K := by linarith
  have hs0 : 0<S := by linarith
  have h₁ : 8*S≤γ*t := ht.1
  have h₂ : γ*t≤12*S := ht.2
  have ht0 : 0<t := hpos t ht
  have htmax : t≤ A*S*K^2 := by
    have hh : (w/2)*t ≤ (K^2*γ)*t := mul_le_mul_of_nonneg_right hγ.le ht0.le
    have hb := mul_le_mul_of_nonneg_left h₂ (sq_nonneg K)
    change t ≤ 24 / w * S * K^2
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hw]
    nlinarith only [hh,hb]
  have hlog' : 14*log K ≤ 15*S := by
    have hh := (div_lt_iff₀ hs0).mp hlog
    linarith
  have hkExp : K^14 ≤ exp (15*S) := by
    rw [←Real.exp_log hk0,←Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by simpa [Real.log_exp] using hlog')
  have hweight : K^14*exp (-2*(γ*t)) ≤ exp (-S) := by
    calc
      _ ≤ exp (15*S)*exp (-2*(γ*t)) := mul_le_mul_of_nonneg_right hkExp (Real.exp_pos _).le
      _ = exp (15*S + -2*(γ*t)) := (Real.exp_add ..).symm
      _ ≤ exp (-S) := Real.exp_le_exp.mpr (by linarith)
  have hγt : γ*t ≤ t := mul_le_of_le_one_left ht0.le hγ1.le
  have ht1 : 1≤t := by linarith
  have hrt := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (3/2:ℝ)≤2)
  rw [Real.rpow_two] at hrt
  have hT := hrt.trans (sq_le_sq' (by linarith) htmax)
  calc
    _ ≤ (abs C)*K^10*(A*S*K^2)^2*exp (-2*(γ*t)) := by
      gcongr
      exact le_abs_self _
    _ = ((abs C)*A^2*S^2)*(K^14*exp (-2*(γ*t))) := by ring
    _ ≤ ((abs C)*A^2*S^2)*exp (-S) := mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = ((abs C)*A^2)*(S^2*exp (-S)) := by ring
    _ < ε := hsmall
end ABCFormal.MovingWindow
