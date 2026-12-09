import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Elementary complex trigonometric norm bounds shared by the analytic modules. -/

noncomputable section
namespace Twilight

theorem norm_cosh_le_exp_abs_re (z : ℂ) :
    ‖Complex.cosh z‖ ≤ Real.exp |z.re| := by
  rw [Complex.cosh, norm_div]
  have ha : ‖Complex.exp z + Complex.exp (-z)‖ ≤
      Real.exp z.re + Real.exp (-z.re) := by
    simpa only [Complex.norm_exp, Complex.neg_re] using norm_add_le (Complex.exp z) (Complex.exp (-z))
  have h₁ := Real.exp_le_exp.mpr (le_abs_self z.re)
  have h₂ := Real.exp_le_exp.mpr (neg_le_abs z.re)
  norm_num only [Complex.norm_ofNat]
  linarith

theorem norm_sinh_le_exp_abs_re (z : ℂ) :
    ‖Complex.sinh z‖ ≤ Real.exp |z.re| := by
  rw [Complex.sinh, norm_div]
  have ha : ‖Complex.exp z - Complex.exp (-z)‖ ≤
      Real.exp z.re + Real.exp (-z.re) := by
    simpa only [Complex.norm_exp, Complex.neg_re] using norm_sub_le (Complex.exp z) (Complex.exp (-z))
  have h₁ := Real.exp_le_exp.mpr (le_abs_self z.re)
  have h₂ := Real.exp_le_exp.mpr (neg_le_abs z.re)
  norm_num only [Complex.norm_ofNat]
  linarith

theorem norm_cos_le_exp_abs_im (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h := norm_cosh_le_exp_abs_re (z * Complex.I)
  simpa [Complex.cosh_mul_I] using h

theorem norm_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h := norm_sinh_le_exp_abs_re (z * Complex.I)
  simpa [Complex.sinh_mul_I, norm_mul] using h

end Twilight
