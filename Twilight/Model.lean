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

/-!
# Exact elementary identities for the square-barrier model

This file proves exact identities and explicit scalar limits. It does not identify the matching denominator
with the resolvent of a self-adjoint differential operator. In particular no
spectral representation or contour deformation is assumed as a global axiom.

The complex matching formula uses explicit removable values at `k = 0` and
`K = 0`: in a field Lean defines `x / 0 = 0`, so the unextended quotient would
give the wrong threshold and barrier-top values.
-/

noncomputable section

namespace Twilight

open Filter
open scoped Topology

/-- Complex sine quotient with its correct removable value. -/
def sineQuotient (k : ℂ) : ℂ :=
  if k = 0 then 1 else Complex.sin k / k

/-- `sinh (K * ell) / K` with its correct removable value at `K = 0`. -/
def sinhOverK (K ell : ℂ) : ℂ :=
  if K = 0 then ell else Complex.sinh (K * ell) / K

@[simp] theorem sineQuotient_zero : sineQuotient 0 = 1 := by simp [sineQuotient]

@[simp] theorem sinhOverK_zero (ell : ℂ) : sinhOverK 0 ell = ell := by simp [sinhOverK]

/-- The same algebraic determinant identity in the complex variables, now
including `K = 0` through the correct removable extension. -/
theorem transfer_determinant_complex (K ell : ℂ) :
    Complex.cosh (K * ell) ^ 2 - K ^ 2 * (sinhOverK K ell) ^ 2 = 1 := by
  by_cases hK : K = 0
  · subst K
    simp
  · simp only [sinhOverK, ite_eq_right hK]
    have hcancel : K ^ 2 * (Complex.sinh (K * ell) / K) ^ 2 =
        Complex.sinh (K * ell) ^ 2 := by field_simp [hK]
    rw [hcancel]
    exact Complex.cosh_sq_sub_sinh_sq _

end Twilight
