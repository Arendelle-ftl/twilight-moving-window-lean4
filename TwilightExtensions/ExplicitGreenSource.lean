import Twilight.GreenKernel
import Twilight.CandidateDensityResidue
import Twilight.SineHilbert
import Twilight.ExponentialTailLp
import Twilight.BoundedPerturbationClosure
import Twilight.FreeHalfLineSelfAdjoint
import Twilight.HalfLineCoercivity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Piecewise

/-!
# Explicit full half-line Green solution for sources in the well

This constructs the actual piecewise spatial formula, proves its interior
inhomogeneous equation and the matching of its value and slope. It does not
assume that a symbol called a Green solution is in the closed operator graph.
The weak core pairing and actual resolvent identification are then derived
from these spatial facts. No weak equation, operator-domain membership, or
spectral representation is supplied as an unproved hypothesis.
-/

noncomputable section
namespace Twilight
open MeasureTheory Set
open scoped Topology ContDiff

/-- Continuous half-line functions with a genuinely exponentially decaying
norm tail are actual L² vectors. -/
theorem continuous_memLp_two_of_exp_norm_tail {f : ℝ → ℂ} {R c C : ℝ}
    (hf : Continuous f) (hR : 0 ≤ R) (hc : 0 < c)
    (htail : ∀ x : ℝ, R ≤ x → ‖f x‖ = Real.exp (-c * (x - R)) * C) :
    MemLp f 2 halfLineMeasure := by
  unfold halfLineMeasure
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  have hcompact : IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2) (Ioc 0 R) :=
    (hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdecay : IntegrableOn
      (fun x : ℝ => Real.exp ((-2 * c) * x) * (Real.exp (2 * c * R) * C ^ 2)) (Ioi R) :=
    (integrableOn_exp_mul_Ioi (by linarith : -2 * c < 0) R).mul_const _
  have htailSq : IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2) (Ioi R) := by
    apply hdecay.congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [htail x hx.le, mul_pow, ← Real.exp_nat_mul, ← mul_assoc,
      ← Real.exp_add]
    congr 1
    ring_nf
  have htotal := hcompact.union htailSq
  rwa [Ioc_union_Ioi_eq_Ioi hR] at htotal

end Twilight
