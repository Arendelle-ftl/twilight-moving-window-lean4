import Twilight.HalfLineOperator
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral

/-! Uniform half-line row integral for a two-sided decaying exponential. -/
namespace ABCFormal.PaperSchur
open MeasureTheory Real Set Twilight

theorem row_bound {k : ℝ} (hk : 0<k) :
    ∃ M : ℝ, 0<M ∧ ∀ x : ℝ,
      Integrable (fun y : ℝ => Real.exp (-k*|x-y|)) halfLineMeasure ∧
      (∫ y, Real.exp (-k*|x-y|) ∂halfLineMeasure) ≤ M := by
  let g := fun y : ℝ => Real.exp (-k*|y|)
  refine ⟨|∫ y : ℝ, g y|+1,by positivity,?_⟩
  intro x
  let f := fun y : ℝ => g (x-y)
  have left : IntegrableOn f (Iic x) := by
    apply IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hk x).const_mul (Real.exp (-k*x))) _ measurableSet_Iic
    intro y hy
    dsimp [f,g]
    rw [←Real.exp_add,abs_of_nonneg (sub_nonneg.mpr hy)]
    ring_nf
  have right : IntegrableOn f (Ioi x) := by
    apply IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) x).const_mul (Real.exp (k*x))) _ measurableSet_Ioi
    intro y hy
    dsimp [f,g]
    rw [←Real.exp_add,abs_of_neg (sub_neg.mpr hy)]
    ring_nf
  have hf : Integrable f := by
    rw [←integrableOn_univ,←Iic_union_Ioi (a:=x),integrableOn_union]
    exact ⟨left,right⟩
  have hI : (∫ y : ℝ, f y) = ∫ y : ℝ, g y := integral_sub_left_eq_self g volume x
  have hB := setIntegral_le_integral (s:=Ioi (0:ℝ)) hf (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)
  change (∫ y in Ioi (0:ℝ), f y) ≤ ∫ y, f y at hB
  rw [hI] at hB
  exact ⟨hf.integrableOn,hB.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

end ABCFormal.PaperSchur
