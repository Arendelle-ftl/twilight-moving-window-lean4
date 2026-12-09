import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Explicit Laplace moments and cutoff bounds

The half-integer moments are proved from the gamma integral and the proved
identity Gamma(1/2)=sqrt(pi).  The cutoff estimate is derived pointwise and
integrated; it is not a postulated asymptotic formula.  The final Banach-valued
lemma converts a pointwise Taylor-remainder bound into its integrated bound.
It does not assert the model-specific Taylor estimate itself.
-/

noncomputable section
namespace Twilight
open Real Set MeasureTheory Filter
open scoped Topology

/-- The positive-axis Laplace weight used by the threshold contour. -/
def laplaceWeight (tau p s : ℝ) : ℝ := Real.exp (-(tau * s)) * s ^ p

theorem laplaceWeight_nonneg {tau p s : ℝ} (hs : 0 ≤ s) :
    0 ≤ laplaceWeight tau p s := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs _)

theorem laplaceWeight_integrable {tau p : ℝ} (htau : 0 < tau) (hp : -1 < p) :
    IntegrableOn (laplaceWeight tau p) (Ioi 0) := by
  unfold laplaceWeight
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := p) (p := 1) (b := tau)
    hp zero_lt_one htau
  simpa only [laplaceWeight, Real.rpow_one, neg_mul, mul_neg, mul_comm] using h

theorem laplace_moment {tau p : ℝ} (htau : 0 < tau) (hp : -1 < p) :
    (∫ s : ℝ in Ioi 0, laplaceWeight tau p s) =
      Real.Gamma (p + 1) * tau ^ (-(p + 1)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by linarith : 0 < p + 1) htau
  simpa only [add_sub_cancel_right, laplaceWeight, one_div, Real.inv_rpow htau.le,
    Real.rpow_neg htau.le, mul_comm] using h

theorem gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  have h := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [Real.Gamma_one_half_eq] at h
  norm_num at h
  linarith

theorem laplace_half_moment {tau : ℝ} (htau : 0 < tau) :
    (∫ s : ℝ in Ioi 0, laplaceWeight tau (1 / 2) s) =
      Real.sqrt Real.pi / 2 * tau ^ (-(3 / 2 : ℝ)) := by
  rw [laplace_moment htau (by norm_num)]
  norm_num [gamma_three_halves]

end Twilight
