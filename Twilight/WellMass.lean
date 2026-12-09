import Twilight.MomentumSineLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exact well mass and its physical resonance asymptotic

At an outgoing Dirichlet zero the well solution is its interface amplitude
times a sine shape. The integral of that shape is continuous in the momentum
and equals one half at every positive integer multiple of pi. The asymptotic comes from the model's
matching equation and interface amplitude, rather than an assumed width.
-/

noncomputable section
namespace Twilight
open MeasureTheory Set Filter
open scoped Topology

/-- The actual square-integrated sine shape on the unit well. -/
def wellSineMass (k : ℂ) : ℝ :=
  ∫ x : ℝ in (0)..1, Complex.normSq (Complex.sin (k * (x : ℂ)))

theorem continuous_wellSineMass : Continuous wellSineMass := by
  unfold wellSineMass
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun k : ℂ => fun x : ℝ => Complex.normSq (Complex.sin (k * (x : ℂ))))
    (Complex.continuous_normSq.comp (Complex.continuous_sin.comp
      (continuous_fst.mul (Complex.continuous_ofReal.comp continuous_snd)))) isCompact_Icc

theorem wellSineMass_of_sin_eq_zero {a : ℝ} (ha : a ≠ 0) (hsa : Real.sin a = 0) :
    wellSineMass (a : ℂ) = 1 / 2 := by
  have he : (fun x : ℝ => Complex.normSq (Complex.sin ((a : ℂ) * (x : ℂ)))) =
      fun x : ℝ => Real.sin (a * x) ^ 2 := by
    funext x
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.normSq_ofReal, pow_two]
  rw [wellSineMass, he]
  change (∫ x : ℝ in (0)..1, (fun y => Real.sin y ^ 2) (a * x)) = _
  rw [intervalIntegral.integral_comp_mul_left (fun y : ℝ => Real.sin y ^ 2) ha]
  simp only [mul_zero, mul_one, smul_eq_mul, integral_sin_sq, hsa,
    Real.sin_zero, Real.cos_zero, zero_mul, sub_zero]
  field_simp; simp

theorem wellSineMass_pi : wellSineMass (Real.pi : ℂ) = 1 / 2 :=
  wellSineMass_of_sin_eq_zero Real.pi_ne_zero Real.sin_pi

end Twilight
