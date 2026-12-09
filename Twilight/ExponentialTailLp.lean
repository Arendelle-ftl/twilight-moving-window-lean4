import Twilight.HalfLineOperator
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Square integrability from a concrete exponential tail

A continuous function on the half-line is square integrable if it agrees
with an explicitly decaying exponential outside a compact interval.
-/

noncomputable section
namespace Twilight
open MeasureTheory Set

/-- The compact part is integrable by continuity; the squared tail is the
integrable function `exp(-2x) * ‖C‖²`. -/
theorem continuous_memLp_two_of_exp_tail {f : ℝ → ℂ} {R : ℝ} {C : ℂ}
    (hf : Continuous f) (hR : 0 ≤ R)
    (htail : ∀ x : ℝ, R ≤ x → f x = (Real.exp (-x) : ℂ) * C) :
    MemLp f 2 halfLineMeasure := by
  unfold halfLineMeasure
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  have hcompact : IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2) (Ioc 0 R) :=
    (hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdecay : IntegrableOn
      (fun x : ℝ => Real.exp ((-2 : ℝ) * x) * ‖C‖ ^ 2) (Ioi R) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) R).mul_const _
  have htailSq : IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2) (Ioi R) := by
    apply hdecay.congr_fun _ measurableSet_Ioi
    intro x hx
    have he : Real.exp ((-2 : ℝ) * x) = Real.exp (-x) ^ 2 := by
      rw [show (-2 : ℝ) * x = (2 : ℕ) * (-x) by push_cast; ring,
        Real.exp_nat_mul]
    dsimp only
    rw [htail x hx.le, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, he]
  have htotal := hcompact.union htailSq
  rwa [Ioc_union_Ioi_eq_Ioi hR] at htotal

end Twilight
