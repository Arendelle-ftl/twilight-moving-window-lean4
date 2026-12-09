import ABCFormal.MovingUnitaryResolvent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Operator norm holomorphy of the actual Hamiltonian resolvent

The total function is assigned zero on the real axis solely to give it type
`ℂ → (HalfLineSpace →L[ℂ] HalfLineSpace)`. All conclusions below are local to
nonreal energies, where it is the actual inverse already constructed in
`HamiltonianResolvent`. No spectral representation is assumed.
-/

noncomputable section
open Filter
open scoped Topology
namespace ABCFormal.MovingEvolution
open Twilight
open ABCFormal.ProfileModel (Barrier)

/-- The actual resolvent off the real axis, extended by zero on the real axis. -/
def totalHalfLineResolvent (barrier : DirichletFamily) (q : ℝ) (z : ℂ) :
    HalfLineSpace →L[ℂ] HalfLineSpace :=
  if hz : z.im ≠ 0 then halfLineResolvent barrier q z hz else 0

@[simp] theorem totalHalfLineResolvent_of_nonreal (barrier : DirichletFamily) (q : ℝ) (z : ℂ)
    (hz : z.im ≠ 0) :
    totalHalfLineResolvent barrier q z = halfLineResolvent barrier q z hz := by
  simp only [totalHalfLineResolvent, dite_eq_left hz]

@[simp] theorem totalHalfLineResolvent_of_real (barrier : DirichletFamily) (q : ℝ) (z : ℂ)
    (hz : z.im = 0) : totalHalfLineResolvent barrier q z = 0 := by
  simp only [totalHalfLineResolvent, hz, ne_eq, not_true_eq_false, dite_eq_right, not_false_eq_true]

theorem totalHalfLineResolvent_norm_le (barrier : DirichletFamily) (q : ℝ) (z : ℂ) :
    ‖totalHalfLineResolvent barrier q z‖ ≤ 1 / |z.im| := by
  by_cases hz : z.im ≠ 0
  · simpa only [totalHalfLineResolvent_of_nonreal barrier q z hz] using
      halfLineResolvent_norm_le barrier q z hz
  · simp only [not_not] at hz
    simp [hz]

end ABCFormal.MovingEvolution
