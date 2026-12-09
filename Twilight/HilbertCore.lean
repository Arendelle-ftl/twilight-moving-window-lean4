import Twilight.Model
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
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Twilight.Shapes

/-!
# Rank-one operators and quantitative stability of the spatial angle

These operator statements work in an actual complex inner-product space.  The
angle lemma removes the need to assume an angle estimate once a norm estimate
for the resonance shape is available.  Convergence of the concrete resonance
shape, and its identification with the spectral residue, remain separate tasks.
-/

noncomputable section

namespace Twilight

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

end Hilbert

open MeasureTheory

/-- A sine mode represented by a continuous function. Index zero denotes the
first nonzero sine mode, as in the resonance numbering. -/
def sineModeFunction (n : ℕ) (x : ℝ) : ℂ :=
  (Real.sin (((n : ℝ) + 1) * Real.pi * x) : ℂ)

end Twilight
