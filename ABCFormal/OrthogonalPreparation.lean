import ABCFormal.Volterra
import Mathlib.Tactic

/-! For every continuous positive interior threshold mode a nonzero, boxed
Dirichlet preparation can have precisely zero threshold overlap. -/
noncomputable section
namespace ABCFormal
open Set MeasureTheory
open scoped Interval

theorem exists_boxed_zero_overlap {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hp : ∀ x ∈ Ioo 0 1, 0 < u x) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ ψ 0 = 0 ∧ ψ 1 = 0 ∧
      (∃ x ∈ Ioo (0:ℝ) 1, ψ x ≠ 0) ∧ (∫ x in (0:ℝ)..1, u x * ψ x) = 0 := by
  let b := fun x : ℝ => x*(1-x)
  let f := fun x : ℝ => u x * b x
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hf : ContinuousOn f (Icc 0 1) := hu.mul hb.continuousOn
  have hfi : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
  let D := ∫ x in (0:ℝ)..1, f x
  let N := ∫ x in (0:ℝ)..1, x*f x
  have hD : 0 < D := intervalIntegral.intervalIntegral_pos_of_pos_on hfi
    (fun x hx => mul_pos (hp x hx) (mul_pos hx.1 (sub_pos.mpr hx.2))) zero_lt_one
  refine ⟨fun x => b x*(x-N/D), by fun_prop, by simp [b], by simp [b], ?_, ?_⟩
  · by_cases h : (1/3:ℝ) = N/D
    · refine ⟨2/3, by constructor <;> norm_num, ?_⟩
      rw [← h]
      norm_num [b]
    · exact ⟨1/3, by constructor <;> norm_num,
        mul_ne_zero (by norm_num [b]) (sub_ne_zero.mpr h)⟩
  · have he : (fun x => u x * (b x*(x-N/D))) =
          fun x => x * f x - (N/D) * f x := by funext x; dsimp [f]; ring
    have hxi : IntervalIntegrable (fun x : ℝ => x*f x) volume 0 1 :=
      (continuousOn_id.mul hf).intervalIntegrable_of_Icc zero_le_one
    have hcf : IntervalIntegrable (fun x : ℝ => (N/D)*f x) volume 0 1 := hfi.const_mul _
    rw [he, intervalIntegral.integral_sub hxi hcf, intervalIntegral.integral_const_mul]
    change N - N/D * D = 0
    rw [div_mul_cancel₀ N hD.ne', sub_self]

end ABCFormal
