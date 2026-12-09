import Twilight.HalfLineGraphApproximation
import Twilight.FreeGreenSource

/-!
# Self-adjointness of the concrete free Dirichlet realization

The explicit Green solution for compact smooth data belongs to the actual
operator graph closure by smooth L² cutoff approximation. Thus H₀+1 has dense
range. Its already proved closed range is the whole Hilbert space, and the
adjoint-domain cancellation argument proves self-adjointness.
-/

noncomputable section
open MeasureTheory Filter Function
open scoped Topology ContDiff
namespace Twilight

@[simp] theorem halfLineCoreHamiltonian_zero (ell : ℝ) :
    halfLineCoreHamiltonian 0 ell = dirichletCoreOperator := by
  simp [halfLineCoreHamiltonian, halfLinePotential]

theorem closedFreeHalfLineHamiltonian_graph (ell : ℝ) :
    (closedHalfLineHamiltonian 0 ell).graph = dirichletCoreOperator.graph.topologicalClosure := by
  change (halfLineCoreHamiltonian 0 ell).closure.graph = _
  rw [← (halfLineCoreHamiltonian_closable 0 ell).graph_closure_eq_closure_graph]
  rw [halfLineCoreHamiltonian_zero]

/-- The range of the actual closed free operator H₀+1 contains every concrete
smooth compact Dirichlet source. The solution is constructed using Green's formula. -/
theorem freeShift_range_contains_core (ell : ℝ) {h : HalfLineSpace}
    (hh : h ∈ dirichletCoreOperator.domain) :
    h ∈ Set.range (shiftedHalfLineHamiltonian 0 ell) := by
  obtain ⟨f, hf, hfc, _, hhf, _⟩ := dirichletCoreOperator_spec ⟨h, hh⟩
  obtain ⟨u, hu, hu0, hL, hL', hL'', heq⟩ := exists_smooth_dirichlet_free_solution hf hfc
  have hg := smoothDirichlet_mem_closureGraph hu hu0 hL hL' hL''
  rw [← closedFreeHalfLineHamiltonian_graph ell] at hg
  obtain ⟨w, hw, hHw⟩ := ((closedHalfLineHamiltonian 0 ell).mem_graph_iff).mp hg
  refine ⟨w, ?_⟩
  change (w : HalfLineSpace) + closedHalfLineHamiltonian 0 ell w = h
  rw [hw, hHw]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (hL.toLp u) (hL''.neg.toLp (-deriv (deriv u))),
    hL.coeFn_toLp, hL''.neg.coeFn_toLp, hhf] with x hadd hx hy hz
  rw [hadd]
  change hL.toLp u x + hL''.neg.toLp (-deriv (deriv u)) x = h x
  rw [hx, hy, hz]
  simpa only [Pi.neg_apply, add_comm] using heq x

/-- Genuine surjectivity of H₀+1 on L²((0,∞)): closed range plus the explicit
Green construction on a previously proved dense domain. -/
theorem shiftedFreeHalfLineHamiltonian_surjective (ell : ℝ) :
    Function.Surjective (shiftedHalfLineHamiltonian 0 ell) := by
  intro h
  exact closure_minimal (fun f hf => freeShift_range_contains_core ell hf)
    (shiftedHalfLineHamiltonian_range_closed 0 ell) (dirichletCoreOperator_dense_domain h)

/-- The actual graph closure of the free Dirichlet differential operator is
self-adjoint. No self-adjoint-domain or spectral hypothesis is supplied. -/
theorem closedFreeHalfLineHamiltonian_selfAdjoint (ell : ℝ) :
    IsSelfAdjoint (closedHalfLineHamiltonian 0 ell) := by
  let T := closedHalfLineHamiltonian 0 ell
  have hTd : Dense (T.domain : Set HalfLineSpace) := closedHalfLineHamiltonian_dense_domain 0 ell
  have hTs : T.IsFormalAdjoint T := closedHalfLineHamiltonian_symmetric 0 ell
  have hle : T ≤ T.adjoint := hTs.le_adjoint hTd
  have hdom : T.adjoint.domain ≤ T.domain := by
    intro y hy
    obtain ⟨w, hw⟩ := shiftedFreeHalfLineHamiltonian_surjective ell (T.adjoint ⟨y, hy⟩ + y)
    have heq : y = (w : HalfLineSpace) := by
      apply sub_eq_zero.mp
      obtain ⟨v, hv⟩ := shiftedFreeHalfLineHamiltonian_surjective ell (y - (w : HalfLineSpace))
      have hinner := congrArg (fun z : HalfLineSpace => @inner ℂ HalfLineSpace _ z (v : HalfLineSpace)) hw
      change @inner ℂ HalfLineSpace _ ((w : HalfLineSpace) + T w) v =
        @inner ℂ HalfLineSpace _ (T.adjoint ⟨y, hy⟩ + y) v at hinner
      rw [inner_add_left, inner_add_left] at hinner
      rw! [hTs w v, LinearPMap.adjoint_isFormalAdjoint hTd ⟨y, hy⟩ v] at hinner
      have hz : @inner ℂ HalfLineSpace _ (y - (w : HalfLineSpace))
          (shiftedHalfLineHamiltonian 0 ell v) = 0 := by
        change @inner ℂ HalfLineSpace _ (y - (w : HalfLineSpace))
          ((v : HalfLineSpace) + T v) = 0
        rw [inner_sub_left, inner_add_right, inner_add_right]
        linear_combination -hinner
      rw [hv] at hz
      exact (inner_self_eq_zero).mp hz
    exact heq ▸ w.property
  apply LinearPMap.isSelfAdjoint_def.mpr
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

end Twilight
