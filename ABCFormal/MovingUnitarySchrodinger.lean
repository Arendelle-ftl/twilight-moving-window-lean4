import ABCFormal.MovingUnitaryGroup
import ABCFormal.MovingUnitaryGenerator

/-!
# The actual half-line Schrödinger evolution and its generator

The bounded-flow strong limit has been constructed in `UnitaryEvolution`.
Here all generator-identification lemmas are instantiated for that limit.
There is no assumed evolution, decomposition, or generator equation.
-/

noncomputable section
open Filter
open scoped Topology
namespace ABCFormal.MovingEvolution
open Twilight
open ABCFormal.ProfileModel (Barrier)

theorem halfLineUnitaryEvolution_approximation (barrier : DirichletFamily) (q t : ℝ) (u : HalfLineSpace) :
    Tendsto (fun n : ℕ => boundedHamiltonianFlow
      (integerYosidaHamiltonian barrier q n) t u)
      atTop (𝓝 (halfLineUnitaryEvolution barrier q t u)) := by
  simpa [integerYosidaFlow] using integerYosidaFlow_tendsto barrier q t u

/-- Actual strong derivative, proved for the constructed evolution and the
actual closed Hamiltonian. -/
theorem halfLineUnitaryEvolution_hasDerivAt
    (barrier : DirichletFamily) (q t : ℝ) (u : (closedHalfLineHamiltonian barrier q).domain) :
    HasDerivAt (fun s => halfLineUnitaryEvolution barrier q s (u : HalfLineSpace))
      (halfLineUnitaryEvolution barrier q t
        ((-Complex.I) • closedHalfLineHamiltonian barrier q u)) t :=
  strongYosidaFlow_hasDerivAt barrier q (halfLineUnitaryEvolution barrier q)
    (halfLineUnitaryEvolution_approximation barrier q)
    (continuous_halfLineUnitaryEvolution_apply barrier q) u t

end ABCFormal.MovingEvolution
