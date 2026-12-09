import Twilight.TrigBounds
import Twilight.AnalyticModel
import Twilight.TransferBounds
import Twilight.EntireEnergy
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Explicit complex derivative estimates for the matching denominator

The estimates in this module are obtained from the concrete formula. They
are not hypotheses asserting an unproved derivative bound. Converting the
geometric wave-number bounds to a uniform all-energy strip is a separate step.
-/

noncomputable section
namespace Twilight

theorem squareRoot_re_bound {K w : ℂ} (hs : K ^ 2 = w)
    (hre : w.re ≤ 0) (him : |w.im| ≤ 1) : |K.re| ≤ 1 := by
  have hn : ‖K‖ ^ 2 = ‖w‖ := by rw [← norm_pow, hs]
  have hr := congrArg Complex.re hs
  simp only [pow_two, Complex.mul_re] at hr
  have hb := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonpos hre] at hb
  have hsq := Complex.sq_norm_sub_sq_im K
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).1
  rw [sq_abs]
  nlinarith only [hn, hr, hb, hsq, him]

end Twilight
