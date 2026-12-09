import Twilight.StripBounds
import Mathlib.Analysis.Complex.Liouville

/-!
# Barrier-top-safe estimates for intermediate energies

The quotient bound below retains the removable value at `K = 0`. This is
essential for estimates that cross the top of the square barrier.
-/

noncomputable section
namespace Twilight

theorem norm_sinh_le_norm_mul_exp_abs_re (z : ℂ) :
    ‖Complex.sinh z‖ ≤ ‖z‖ * Real.exp |z.re| := by
  let f : ℝ → ℂ := fun t => Complex.sinh ((t : ℂ) * z)
  let fp : ℝ → ℂ := fun t => Complex.cosh ((t : ℂ) * z) * z
  have hf (t : ℝ) : HasDerivAt f (fp t) t := by
    simpa only [f, fp, Function.comp_def, id_eq, one_mul] using
      ((Complex.hasDerivAt_sinh ((t : ℂ) * z)).comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).mul_const z)).comp_ofReal
  have hb (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖fp t‖ ≤ Real.exp |z.re| * ‖z‖ := by
    have hr : |((t : ℂ) * z).re| ≤ |z.re| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, abs_mul, abs_of_nonneg ht.1]
      nlinarith only [ht.2.le, abs_nonneg z.re]
    exact (by
      dsimp only [fp]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((norm_cosh_le_exp_abs_re _).trans (Real.exp_le_exp.mpr hr)) (norm_nonneg z))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hf t).hasDerivWithinAt) hb
  simpa [f, mul_comm] using h

/-- Uniform at the removable barrier top; no inverse power of `K` occurs. -/
theorem norm_sinhOverK_le (K ell : ℂ) :
    ‖sinhOverK K ell‖ ≤ ‖ell‖ * Real.exp |(K * ell).re| := by
  by_cases hK : K = 0
  · simp [hK, sinhOverK]
  have hKn : 0 < ‖K‖ := norm_pos_iff.mpr hK
  rw [sinhOverK, ite_eq_right hK, norm_div]
  calc
    _ ≤ (‖K * ell‖ * Real.exp |(K * ell).re|) / ‖K‖ :=
      (div_le_div_iff_of_pos_right hKn).2 (norm_sinh_le_norm_mul_exp_abs_re _)
    _ = ‖ell‖ * Real.exp |(K * ell).re| := by rw [norm_mul]; field_simp

end Twilight
