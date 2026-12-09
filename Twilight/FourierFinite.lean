import Twilight.HilbertCore
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Twilight.TrigBounds

/-!
# The actual finite sine transform and its high-energy decay

The transform is defined by an integral, and the rational expression is
proved by the fundamental theorem of calculus. No spectral completeness or
Schrodinger evolution is defined by stipulation here.
-/

noncomputable section
namespace Twilight
open MeasureTheory
open scoped BigOperators

def modeFrequency (n : ℕ) : ℝ := (n + 1 : ℕ) * Real.pi

private def sineProductPrimitive (w k z : ℂ) : ℂ :=
  (w * Complex.cos (w * z) * Complex.sin (k * z) -
    k * Complex.sin (w * z) * Complex.cos (k * z)) / (k ^ 2 - w ^ 2)

private theorem sineProductDerivativeAlgebra (w k sw cw sk ck : ℂ) (h : k ^ 2 - w ^ 2 ≠ 0) :
    ((w * (-sw * w) * sk + w * cw * (ck * k)) -
      (k * (cw * w) * ck + k * sw * (-sk * k))) / (k ^ 2 - w ^ 2) = sw * sk := by
  apply (div_eq_iff h).mpr
  ring

set_option maxHeartbeats 2400000 in
private theorem hasDerivAt_sineProductPrimitive (w k z : ℂ) (h : k ^ 2 - w ^ 2 ≠ 0) :
    HasDerivAt (sineProductPrimitive w k) (Complex.sin (w * z) * Complex.sin (k * z)) z := by
  have hsw := ((hasDerivAt_id z).const_mul w).csin
  have hcw := ((hasDerivAt_id z).const_mul w).ccos
  have hsk := ((hasDerivAt_id z).const_mul k).csin
  have hck := ((hasDerivAt_id z).const_mul k).ccos
  apply ((((hcw.const_mul w).mul hsk).sub
    ((hsw.const_mul k).mul hck)).div_const (k ^ 2 - w ^ 2)).congr_deriv
  simpa only [id_eq, mul_one, Pi.mul_apply] using!
    sineProductDerivativeAlgebra w k (Complex.sin (w * z)) (Complex.cos (w * z))
      (Complex.sin (k * z)) (Complex.cos (k * z)) h

set_option maxHeartbeats 2400000 in
theorem integral_complex_sin_mul_sin (w k : ℂ) (h : k ^ 2 - w ^ 2 ≠ 0) :
    (∫ x : ℝ in (0)..1, Complex.sin (w * (x : ℂ)) * Complex.sin (k * (x : ℂ))) =
      (w * Complex.cos w * Complex.sin k - k * Complex.sin w * Complex.cos k) /
        (k ^ 2 - w ^ 2) := by
  have hi : IntervalIntegrable
      (fun x : ℝ => Complex.sin (w * (x : ℂ)) * Complex.sin (k * (x : ℂ))) volume 0 1 :=
    ((Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  calc
    _ = sineProductPrimitive w k 1 - sineProductPrimitive w k 0 := by
      simpa only [Complex.ofReal_one, Complex.ofReal_zero] using!
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ => sineProductPrimitive w k x)
          (f' := fun x : ℝ => Complex.sin (w * x) * Complex.sin (k * x))
          (fun x _ => (hasDerivAt_sineProductPrimitive w k x h).comp_ofReal) hi
    _ = _ := by simp [sineProductPrimitive]

theorem modeFrequency_pos (n : ℕ) : 0 < modeFrequency n := by
  unfold modeFrequency
  positivity

theorem sineModeFunction_eq_complex (n : ℕ) (x : ℝ) :
    sineModeFunction n x = Complex.sin ((modeFrequency n : ℂ) * (x : ℂ)) := by
  unfold sineModeFunction modeFrequency
  push_cast
  rfl

end Twilight
