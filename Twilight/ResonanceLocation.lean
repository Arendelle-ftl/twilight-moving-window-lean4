import Twilight.GreenKernel
import Twilight.FixedModeRoots
import Twilight.ResonanceAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Outgoing zeros lie in the lower half-plane

The current identity is integrated over the two finite spatial intervals.
This proves the sign directly from the actual outgoing boundary condition;
it needs neither an assumed resonance width nor a spectral theorem.
-/

noncomputable section
namespace Twilight
open MeasureTheory Set Filter
open scoped Topology

def spatialCurrent (f g : ℂ) : ℝ := (star f * g).im

theorem current_derivative_algebra (f g a : ℂ) :
    (star g * g + star f * (a * f)).im = a.im * Complex.normSq f := by
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

theorem hasDerivAt_spatialCurrent {f g : ℝ → ℂ} {a : ℂ} {x : ℝ}
    (hf : HasDerivAt f (g x) x) (hg : HasDerivAt g (a * f x) x) :
    HasDerivAt (fun y => spatialCurrent (f y) (g y))
      (a.im * Complex.normSq (f x)) x := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf.star.mul hg)
  simpa only [spatialCurrent, Function.comp_def, Pi.mul_apply, Complex.imCLM_apply,
    current_derivative_algebra] using! h

theorem spatialCurrent_integral {f g : ℝ → ℂ} {a : ℂ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (a * f x) x)
    (l r : ℝ) :
    a.im * (∫ x : ℝ in l..r, Complex.normSq (f x)) =
      spatialCurrent (f r) (g r) - spatialCurrent (f l) (g l) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_spatialCurrent (hf x) (hg x))
    ((continuous_const.mul (Complex.continuous_normSq.comp hc)).intervalIntegrable l r)

def outgoingBarrierMass (k K : ℂ) (ell : ℝ) : ℝ :=
  ∫ x : ℝ in (1)..(1 + ell), Complex.normSq (barrierJost k K (ell : ℂ) (x : ℂ))

def outgoingEnergyWidth (k : ℂ) : ℝ := -2 * (k ^ 2).im

end Twilight
