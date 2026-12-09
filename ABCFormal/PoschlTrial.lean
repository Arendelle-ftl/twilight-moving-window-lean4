import ABCFormal.PoschlCorollaries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Energy bounds in the logarithmically translated, crest-capped cavity. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology Interval
namespace ABCFormal.PoschlTeller

/-- The potential stays uniformly bounded on a fixed interval next to the wall. -/
theorem potential_cavity_inner_bound {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (x : ℝ) :
    potential q (log (c*q)) x ≤ (2*exp x/c)^2 := by
  have he : exp (-(x-log (c*q))) = c*q/exp x := by rw [neg_sub,exp_sub,exp_log (mul_pos hc hq)]
  have hcos : c*q/exp x ≤ 2*cosh (x-log (c*q)) := by
    rw [cosh_eq,he]; linarith [exp_pos (x-log (c*q))]
  have hmul := (div_le_iff₀ (exp_pos x)).mp hcos
  unfold potential
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (cosh_pos _) hc]
  nlinarith

theorem cappedPotential_continuous (q B : ℝ) : Continuous (cappedPotential q B) :=
  (continuous_potential q B).comp (continuous_id.min continuous_const)

end ABCFormal.PoschlTeller
