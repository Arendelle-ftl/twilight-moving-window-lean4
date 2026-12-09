import Twilight.HalfLineOperator
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Density and closure of the concrete half-line Dirichlet core

Density is proved using the fundamental lemma of distributions and Hilbert-space
orthogonality. No spectral representation is assumed.
-/

noncomputable section
open MeasureTheory Filter Function
open scoped Topology ContDiff

namespace Twilight

/-- An L² vector orthogonal to the concrete Dirichlet core vanishes. Smooth
real test functions supported in the open half-line suffice to detect it. -/
theorem dirichletCore_orthogonal_eq_zero (u : HalfLineSpace)
    (hu : u ∈ dirichletCoreOperator.domainᗮ) : u = 0 := by
  have hloc : LocallyIntegrable (u : ℝ → ℂ) halfLineMeasure :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  have hz : ∀ᵐ x ∂halfLineMeasure, x ∈ Set.Ioi (0 : ℝ) → u x = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hloc.locallyIntegrableOn (Set.Ioi 0))
    intro g hg hgc hgs
    have hg0 : g 0 = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => lt_irrefl (0 : ℝ) (hgs h)
    have hcast : ContDiff ℝ ∞ (fun x => (g x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hg
    have hcastc : HasCompactSupport (fun x => (g x : ℂ)) :=
      hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    obtain ⟨w, hw, _⟩ := smoothDirichlet_mem_domain (fun x => (g x : ℂ))
      hcast hcastc (by simp [hg0])
    have hp : @inner ℂ HalfLineSpace _ (w : HalfLineSpace) u = 0 :=
      (dirichletCoreOperator.domain.mem_orthogonal u).mp hu w w.property
    have hi : (∫ x, g x • u x ∂halfLineMeasure) =
        @inner ℂ HalfLineSpace _ (w : HalfLineSpace) u := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hw] with x hx
      rw [hx, RCLike.inner_apply']
      simp [Complex.real_smul]
    exact hi.trans hp
  have hpos : ∀ᵐ x ∂halfLineMeasure, x ∈ Set.Ioi (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  apply Lp.ext
  filter_upwards [hz, hpos, Lp.coeFn_zero ℂ 2 halfLineMeasure] with x hx hp hzero
  exact (hx hp).trans hzero.symm

/-- The actual smooth Dirichlet differential operator has dense domain in
L²((0,∞),ℂ). This is an unconditional theorem for the concrete operator. -/
theorem dirichletCoreOperator_dense_domain :
    Dense (dirichletCoreOperator.domain : Set HalfLineSpace) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply (Submodule.eq_bot_iff _).mpr
  exact fun u hu => dirichletCore_orthogonal_eq_zero u hu

/-- The square-barrier core Hamiltonian has the same dense domain. -/
theorem halfLineCoreHamiltonian_dense_domain (q ell : ℝ) :
    Dense ((halfLineCoreHamiltonian q ell).domain : Set HalfLineSpace) :=
  dirichletCoreOperator_dense_domain

/-- Symmetry against a core vector survives convergence of the graph pair. -/
private theorem halfLine_closureGraph_pairing (q ell : ℝ)
    (p : HalfLineSpace × HalfLineSpace)
    (hp : p ∈ (halfLineCoreHamiltonian q ell).graph.topologicalClosure)
    (u : (halfLineCoreHamiltonian q ell).domain) :
    @inner ℂ HalfLineSpace _ p.2 u =
      @inner ℂ HalfLineSpace _ p.1 (halfLineCoreHamiltonian q ell u) := by
  have hc : IsClosed {r : HalfLineSpace × HalfLineSpace |
      @inner ℂ HalfLineSpace _ r.2 u =
        @inner ℂ HalfLineSpace _ r.1 (halfLineCoreHamiltonian q ell u)} :=
    isClosed_eq (continuous_snd.inner continuous_const)
      (continuous_fst.inner continuous_const)
  apply closure_minimal (t := {r : HalfLineSpace × HalfLineSpace |
      @inner ℂ HalfLineSpace _ r.2 u =
        @inner ℂ HalfLineSpace _ r.1 (halfLineCoreHamiltonian q ell u)}) ?_ hc hp
  intro r hr
  obtain ⟨v, hv, hAv⟩ := ((halfLineCoreHamiltonian q ell).mem_graph_iff).mp hr
  change @inner ℂ HalfLineSpace _ r.2 u = _
  rw [← hAv, ← hv]
  exact halfLineCoreHamiltonian_symmetric q ell v u

/-- The concrete square-barrier operator is closable; its graph closure is
single-valued because the core domain is dense and the core operator is symmetric. -/
theorem halfLineCoreHamiltonian_closable (q ell : ℝ) :
    (halfLineCoreHamiltonian q ell).IsClosable := by
  have hsingle (p : HalfLineSpace × HalfLineSpace)
      (hp : p ∈ (halfLineCoreHamiltonian q ell).graph.topologicalClosure)
      (hp0 : p.1 = 0) : p.2 = 0 := by
    apply (halfLineCoreHamiltonian_dense_domain q ell).eq_zero_of_inner_left ℂ
    intro u hu
    have h := halfLine_closureGraph_pairing q ell p hp ⟨u, hu⟩
    simpa only [hp0, inner_zero_left] using h
  refine ⟨(halfLineCoreHamiltonian q ell).graph.topologicalClosure.toLinearPMap, ?_⟩
  exact (Submodule.toLinearPMap_graph_eq _ hsingle).symm

/-- The graph closure of the concrete Dirichlet square-barrier differential
operator. Self-adjointness of this closed realization is a separate remaining
claim; the definition does not assume or assert it. -/
def closedHalfLineHamiltonian (q ell : ℝ) : HalfLineSpace →ₗ.[ℂ] HalfLineSpace :=
  (halfLineCoreHamiltonian q ell).closure

theorem closedHalfLineHamiltonian_closed (q ell : ℝ) :
    (closedHalfLineHamiltonian q ell).IsClosed :=
  (halfLineCoreHamiltonian_closable q ell).closure_isClosed

theorem halfLineCoreHamiltonian_le_closed (q ell : ℝ) :
    halfLineCoreHamiltonian q ell ≤ closedHalfLineHamiltonian q ell :=
  (halfLineCoreHamiltonian q ell).le_closure

theorem closedHalfLineHamiltonian_dense_domain (q ell : ℝ) :
    Dense ((closedHalfLineHamiltonian q ell).domain : Set HalfLineSpace) :=
  (halfLineCoreHamiltonian_dense_domain q ell).mono
    (halfLineCoreHamiltonian_le_closed q ell).1

/-- The actual graph closure is symmetric as well as closed and densely defined. -/
theorem closedHalfLineHamiltonian_symmetric (q ell : ℝ) :
    (closedHalfLineHamiltonian q ell).IsFormalAdjoint (closedHalfLineHamiltonian q ell) := by
  intro u v
  have hu : ((u : HalfLineSpace), closedHalfLineHamiltonian q ell u) ∈
      (halfLineCoreHamiltonian q ell).graph.topologicalClosure := by
    rw [(halfLineCoreHamiltonian_closable q ell).graph_closure_eq_closure_graph]
    exact (closedHalfLineHamiltonian q ell).mem_graph u
  have hv : ((v : HalfLineSpace), closedHalfLineHamiltonian q ell v) ∈
      (halfLineCoreHamiltonian q ell).graph.topologicalClosure := by
    rw [(halfLineCoreHamiltonian_closable q ell).graph_closure_eq_closure_graph]
    exact (closedHalfLineHamiltonian q ell).mem_graph v
  have hc : IsClosed {r : HalfLineSpace × HalfLineSpace |
      @inner ℂ HalfLineSpace _ (closedHalfLineHamiltonian q ell u) r.1 =
        @inner ℂ HalfLineSpace _ u r.2} :=
    isClosed_eq (continuous_const.inner continuous_fst)
      (continuous_const.inner continuous_snd)
  apply closure_minimal (t := {r : HalfLineSpace × HalfLineSpace |
      @inner ℂ HalfLineSpace _ (closedHalfLineHamiltonian q ell u) r.1 =
        @inner ℂ HalfLineSpace _ u r.2}) ?_ hc hv
  intro r hr
  obtain ⟨w, hw, hAw⟩ := ((halfLineCoreHamiltonian q ell).mem_graph_iff).mp hr
  have h := halfLine_closureGraph_pairing q ell
    ((u : HalfLineSpace), closedHalfLineHamiltonian q ell u) hu w
  change @inner ℂ HalfLineSpace _ (closedHalfLineHamiltonian q ell u) r.1 =
    @inner ℂ HalfLineSpace _ (u : HalfLineSpace) r.2
  simpa only [hw, hAw] using! h

end Twilight
