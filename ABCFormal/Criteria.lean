import ABCFormal.Threshold
import ABCFormal.Action

/-! Fixed-potential endpoint and action-scale envelope in one statement.
The preparation enters through the scalar overlap and the observation through
the vector u. The denominator consists of the two boundary Jost values. -/
noncomputable section
namespace ABCFormal.Criteria
open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def phase : ℂ := Complex.exp (-(3 * (Real.pi : ℂ)/4) * Complex.I)

def factor (fplus fminus overlap : ℝ → ℂ) (u : ℝ → E) (r : ℝ) : E :=
  (phase * overlap r / ((Real.pi : ℂ) * fplus r * fminus r)) • u r

def leading (fplus fminus overlap : ℝ → ℂ) (u : ℝ → E) : E :=
  (Real.sqrt Real.pi / 2 : ℝ) • factor fplus fminus overlap u 0

omit [CompleteSpace E] in
theorem leading_ne_zero_iff {fplus fminus overlap : ℝ → ℂ} {u : ℝ → E}
    (hp : fplus 0 ≠ 0) (hm : fminus 0 ≠ 0) :
    leading fplus fminus overlap u ≠ 0 ↔ overlap 0 ≠ 0 ∧ u 0 ≠ 0 := by
  have hs : (Real.sqrt Real.pi / 2 : ℝ) ≠ 0 := by positivity
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [leading, factor, phase, smul_eq_zero, hs, hp, hm, hpi, not_or]

end ABCFormal.Criteria
