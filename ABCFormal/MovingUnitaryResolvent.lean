import ABCFormal.OperatorResolvent

/-!
# The actual nonreal resolvent of the closed half-line Hamiltonian

The construction below uses the established closed, densely defined,
self-adjoint Hamiltonian. It does not identify its inverse with the explicit
Jost Green kernel, and makes no assumption about a spectral representation.
-/

noncomputable section
open Filter Function
open scoped Topology
namespace ABCFormal.MovingEvolution
open Twilight
open ABCFormal.ProfileModel (Barrier)

/-- The closed half-line Hamiltonian as a self-adjoint realization. -/
def profileRealization (B : DirichletFamily) (q : ℝ) : OperatorResolvent.Realization HalfLineSpace :=
  ⟨closedHalfLineHamiltonian B q, closedHalfLineHamiltonian_selfAdjoint B q,
    closedHalfLineHamiltonian_closed B q⟩

/-- The inverse takes values in the actual operator domain. -/
def halfLineResolventDomain (barrier : DirichletFamily) (q : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    HalfLineSpace →ₗ[ℂ] (closedHalfLineHamiltonian barrier q).domain :=
  OperatorResolvent.halfLineResolventDomain (profileRealization barrier q) z hz

/-- The actual bounded resolvent (H-z)⁻¹ on the half-line Hilbert space. -/
def halfLineResolvent (barrier : DirichletFamily) (q : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    HalfLineSpace →L[ℂ] HalfLineSpace :=
  OperatorResolvent.halfLineResolvent (profileRealization barrier q) z hz

theorem halfLineResolvent_norm_le (barrier : DirichletFamily) (q : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    ‖halfLineResolvent barrier q z hz‖ ≤ 1 / |z.im| :=
  OperatorResolvent.halfLineResolvent_norm_le (profileRealization barrier q) z hz

/-- The inverse solves the equation for the actual closed Hamiltonian. -/
theorem halfLineResolvent_equation (barrier : DirichletFamily) (q : ℝ) (z : ℂ) (hz : z.im ≠ 0)
    (f : HalfLineSpace) :
    closedHalfLineHamiltonian barrier q (halfLineResolventDomain barrier q z hz f) -
      z • halfLineResolvent barrier q z hz f = f :=
  OperatorResolvent.halfLineResolvent_equation (profileRealization barrier q) z hz f

/-- Any solution in the actual operator domain equals this resolvent value. -/
theorem halfLineResolvent_unique (barrier : DirichletFamily) (q : ℝ) (z : ℂ) (hz : z.im ≠ 0)
    (f : HalfLineSpace) (u : (closedHalfLineHamiltonian barrier q).domain)
    (hu : closedHalfLineHamiltonian barrier q u - z • (u : HalfLineSpace) = f) :
    halfLineResolvent barrier q z hz f = (u : HalfLineSpace) :=
  OperatorResolvent.halfLineResolvent_unique (profileRealization barrier q) z hz f u hu

/-- Resolvent identity, as an equality of actual bounded operators. -/
theorem halfLineResolvent_identity (barrier : DirichletFamily) (q : ℝ) (z w : ℂ)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    halfLineResolvent barrier q z hz - halfLineResolvent barrier q w hw =
      (z - w) • ((halfLineResolvent barrier q z hz).comp
        (halfLineResolvent barrier q w hw)) :=
  OperatorResolvent.halfLineResolvent_identity (profileRealization barrier q) z w hz hw

end ABCFormal.MovingEvolution
