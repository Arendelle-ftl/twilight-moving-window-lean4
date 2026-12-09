import ABCFormal.MovingProbability
import Mathlib.MeasureTheory.Function.L2Space

/-! The phase-independent two-profile bound turns a remainder relative to
the algebraic term into a relative error on the physical well probability. -/
noncomputable section
namespace ABCFormal.MovingProbabilityWindow
open Complex Filter Set MeasureTheory ProfileBox MovingProbability
open scoped Topology Interval

def wellProbability (a : ℝ) (f : ℝ→ℂ) := ∫ x : ℝ in (0:ℝ)..a, ‖f x‖^2

private theorem norm_sq {a : ℝ} (ha : 0≤a) {f : ℝ→ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 a))) :
    ‖hf.toLp f‖^2=wellProbability a f := by
  let μ := volume.restrict (Ioc 0 a)
  have hi : @inner ℂ (Lp ℂ 2 μ) _ (hf.toLp f) (hf.toLp f) =
      ((∫ x, ‖f x‖^2 ∂μ : ℝ):ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx,RCLike.inner_apply']
    exact (Complex.normSq_eq_norm_sq (f x) ▸ Complex.normSq_eq_conj_mul_self).symm
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),hi]
  change (∫ x, ‖f x‖^2 ∂μ) = _
  rw [wellProbability,intervalIntegral.integral_of_le ha]

/-- Uniform probability error on any moving window; L allows the coefficient
of x to be converted to the norm of the threshold profile. -/
theorem relative {a L : ℝ} (ha : 0<a) (hL : 0<L) (P : ℝ→ℂ)
    (hp : Tendsto P atTop (𝓝 (freq a:ℂ))) (W : ℝ→ℝ→Prop)
    (U : ℝ→ℝ→ℝ→ℂ) (c d : ℝ→ℝ→ℂ)
    (hU : ∀ᶠ q in atTop, ∀ t, W q t → MemLp (U q t) 2 (volume.restrict (Ioc 0 a)))
    (hWave : ∀ η : ℝ, 0<η → ∀ᶠ q in atTop, ∀ t, W q t →
      Real.sqrt (wellProbability a (fun x => U q t x - (c q t*mode (P q) x+d q t*(x:ℂ))))
        ≤ η*(L*‖d q t‖)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ t, W q t →
      |wellProbability a (U q t) - profileMass a (P q) (c q t) (d q t)| ≤
        ε*profileMass a (P q) (c q t) (d q t) := by
  obtain ⟨C,hC,H⟩ := coercive ha
  intro ε he
  let δ := min 1 (ε/3)
  have hδ : 0<δ := lt_min one_pos (by positivity)
  have h1 : δ≤1 := min_le_left .. 
  have h3 : δ≤ε/3 := min_le_right ..
  have hδe : δ*(2+δ)≤ε := by
    calc _ ≤ δ*3 := mul_le_mul_of_nonneg_left (by linarith) hδ.le
         _ ≤ _ := by linarith
  have hS := Real.sqrt_pos.mpr hC
  filter_upwards [hp.eventually H,hU,hWave (δ*Real.sqrt C/L) (by positivity)] with q hCo hu hh
  intro t ht
  let m := fun x : ℝ => c q t*mode (P q) x+d q t*(x:ℂ)
  have hmcont : Continuous m := (continuous_const.mul (mode_joint.comp
    (continuous_const.prodMk continuous_id))).add (continuous_const.mul continuous_ofReal)
  have hm : MemLp m 2 (volume.restrict (Ioc 0 a)) :=
    (memLp_two_iff_integrable_sq_norm hmcont.aestronglyMeasurable).mpr
      ((hmcont.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hf := hu t ht
  let v := hm.toLp m
  let u := hf.toLp (U q t)
  have hv : ‖v‖^2=profileMass a (P q) (c q t) (d q t) := norm_sq ha.le hm
  have hu' : ‖u‖^2=wellProbability a (U q t) := norm_sq ha.le hf
  have hsub : ‖u-v‖^2=wellProbability a (fun x => U q t x-m x) := norm_sq ha.le (hf.sub hm)
  have hb := hh t ht
  change Real.sqrt (wellProbability a (fun x => U q t x-m x))≤_ at hb
  rw [←hsub,Real.sqrt_sq (norm_nonneg _)] at hb
  have hc : Real.sqrt C * ‖d q t‖ ≤ ‖v‖ := by
    have h2 : (Real.sqrt C*‖d q t‖)^2≤‖v‖^2 := by
      rw [mul_pow,Real.sq_sqrt hC.le,hv]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) 2) hC.le).trans
        (hCo (c q t) (d q t))
    nlinarith [norm_nonneg v,mul_nonneg hS.le (norm_nonneg (d q t))]
  have herr : ‖u-v‖ ≤ δ*‖v‖ := by
    calc _ ≤ _ := hb
         _ = δ*(Real.sqrt C*‖d q t‖) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hc hδ.le
  rw [←hu',←hv]
  exact (probability_error hδ.le herr).trans (mul_le_mul_of_nonneg_right hδe (sq_nonneg _))

end ABCFormal.MovingProbabilityWindow
