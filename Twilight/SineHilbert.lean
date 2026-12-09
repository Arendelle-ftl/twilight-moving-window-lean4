import Twilight.FourierFinite

/-!
# Orthogonality and normalization of the concrete initial states

The finite sine functions are identified with actual elements of `WellSpace`.
Their normalization and coefficient budget are proved from their integral
inner product, rather than supplied as assumptions about an abstract state.
-/

noncomputable section
namespace Twilight
open MeasureTheory
open scoped BigOperators

theorem modeFrequency_injective : Function.Injective modeFrequency := by
  intro n m h
  unfold modeFrequency at h
  have hc : ((n + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
    mul_right_cancel₀ Real.pi_ne_zero h
  have hn : n + 1 = m + 1 := Nat.cast_inj.mp hc
  exact Nat.add_right_cancel hn

theorem modeFrequency_sin_zero (n : ℕ) : Real.sin (modeFrequency n) = 0 := by
  unfold modeFrequency
  exact Real.sin_nat_mul_pi (n + 1)

theorem modeFrequency_complex_sin_zero (n : ℕ) :
    Complex.sin (modeFrequency n : ℂ) = 0 := by
  rw [← Complex.ofReal_sin, modeFrequency_sin_zero, Complex.ofReal_zero]

theorem integral_sineMode_sq (n : ℕ) :
    (∫ x : ℝ in (0)..1, Real.sin (modeFrequency n * x) ^ 2) = 1 / 2 := by
  have hw := (modeFrequency_pos n).ne'
  change (∫ x : ℝ in (0)..1,
    (fun y => Real.sin y ^ 2) (modeFrequency n * x)) = _
  rw [intervalIntegral.integral_comp_mul_left
    (fun y : ℝ => Real.sin y ^ 2) hw]
  simp only [mul_zero, mul_one, smul_eq_mul, integral_sin_sq,
    Real.sin_zero, Real.cos_zero, modeFrequency_sin_zero]
  field_simp; simp

theorem integral_sineMode_mul (n m : ℕ) :
    (∫ x : ℝ in (0)..1, sineModeFunction n x * sineModeFunction m x) =
      if n = m then (1 / 2 : ℂ) else 0 := by
  by_cases hnm : n = m
  · subst m
    simp only [ite_true]
    have he : (fun x : ℝ => sineModeFunction n x * sineModeFunction n x) =
        fun x : ℝ => ((Real.sin (modeFrequency n * x) ^ 2 : ℝ) : ℂ) := by
      funext x
      unfold sineModeFunction modeFrequency
      push_cast
      ring
    rw [he, intervalIntegral.integral_ofReal, integral_sineMode_sq]
    norm_num
  · rw [ite_eq_right hnm]
    have hden : (modeFrequency m : ℂ) ^ 2 - (modeFrequency n : ℂ) ^ 2 ≠ 0 := by
      intro hz
      have hs : modeFrequency m ^ 2 = modeFrequency n ^ 2 := by exact_mod_cast sub_eq_zero.mp hz
      have he : modeFrequency m = modeFrequency n :=
        (sq_eq_sq₀ (modeFrequency_pos m).le (modeFrequency_pos n).le).mp hs
      exact hnm (modeFrequency_injective he.symm)
    simp_rw [sineModeFunction_eq_complex]
    rw [integral_complex_sin_mul_sin _ _ hden]
    simp [modeFrequency_complex_sin_zero]

end Twilight
