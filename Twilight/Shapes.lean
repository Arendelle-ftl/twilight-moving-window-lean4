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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact integrals of the limiting spatial shapes

These are scalar interval-integral identities.  They do not prove convergence
of the actual resonance vector or identify any spectral projection.
-/

noncomputable section
open MeasureTheory

namespace Twilight

theorem integral_x_sin_frequency {w : ℝ} (hw : w ≠ 0) :
    (∫ x : ℝ in (0)..1, x * Real.sin (w * x)) =
      Real.sin w / w ^ 2 - Real.cos w / w := by
  let F : ℝ → ℝ := fun x => Real.sin (w * x) / w ^ 2 -
    x * Real.cos (w * x) / w
  have hd : ∀ x : ℝ, HasDerivAt F (x * Real.sin (w * x)) x := by
    intro x
    have hsin := ((hasDerivAt_id x).const_mul w).sin
    have hcos := ((hasDerivAt_id x).const_mul w).cos
    apply ((hsin.div_const (w ^ 2)).sub
      (((hasDerivAt_id x).mul hcos).div_const w)).congr_deriv
    dsimp
    field_simp [hw]; ring
  have hi : IntervalIntegrable
      (fun x : ℝ => x * Real.sin (w * x)) volume 0 1 :=
    (continuous_id.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  calc
    _ = F 1 - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi
    _ = _ := by simp [F]

theorem integral_x_sin_pi :
    (∫ x : ℝ in (0)..1, x * Real.sin (Real.pi * x)) = 1 / Real.pi := by
  simpa only [Real.sin_pi, Real.cos_pi, zero_div, zero_sub, neg_div, neg_neg]
    using integral_x_sin_frequency Real.pi_ne_zero

end Twilight
