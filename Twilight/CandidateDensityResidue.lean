import Mathlib.Analysis.Calculus.MeanValue
import Twilight.HilbertCore
import Twilight.MomentumSineLimit
import Twilight.ResonanceAsymptotics
import Twilight.TrigBounds
import Twilight.UniformThresholdAnalytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Local energy residues of the explicit bounded-operator density

The energy variable uses the existing principal square root `energySqrt`.
At a simple matching zero with positive real momentum, the pole-subtracted
operator has a genuine punctured-neighborhood limit. This is a residue of the
explicit kernel expression; no identification with a self-adjoint operator's
spectral measure or resolvent is asserted.
-/
noncomputable section
open Filter
open scoped Topology
namespace Twilight

theorem energySqrt_sq_of_re_pos {k : ℂ} (hk : 0 < k.re) : energySqrt (k ^ 2) = k := by
  simpa only [energySqrt, one_div] using Complex.sq_cpow_two_inv hk

end Twilight
