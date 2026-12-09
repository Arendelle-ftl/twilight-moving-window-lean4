import ABCFormal.MovingUnitaryResolvent

/-!
# Weak equations on the concrete core and the actual resolvent

The hypothesis below tests against the existing smooth compactly supported
Dirichlet core, not against an assumed Sobolev realization. The graph-closure
argument extends that hypothesis to the actual closed Hamiltonian; its proved
self-adjointness then supplies domain membership.

This is a weak-solution bridge. A proposed Green integral must still be shown
to define an L² vector and satisfy its core pairing; no such kernel estimate is
assumed to have been proved here.
-/

noncomputable section
namespace ABCFormal.MovingEvolution
open Twilight
open ABCFormal.ProfileModel (Barrier)

/-- A weak equation tested only on the concrete Dirichlet core extends to the
actual closed operator domain. The proof uses the actual graph closure. -/
theorem core_pairing_extends_to_closed (barrier : DirichletFamily) (q : ℝ) (u w : HalfLineSpace)
    (hcore : ∀ phi : (halfLineCoreHamiltonian barrier q).domain,
      @inner ℂ HalfLineSpace _ w phi =
        @inner ℂ HalfLineSpace _ u (halfLineCoreHamiltonian barrier q phi))
    (phi : (closedHalfLineHamiltonian barrier q).domain) :
    @inner ℂ HalfLineSpace _ w phi =
      @inner ℂ HalfLineSpace _ u (closedHalfLineHamiltonian barrier q phi) := by
  have hclosed : IsClosed {r : HalfLineSpace × HalfLineSpace |
      @inner ℂ HalfLineSpace _ w r.1 = @inner ℂ HalfLineSpace _ u r.2} :=
    isClosed_eq (continuous_const.inner continuous_fst)
      (continuous_const.inner continuous_snd)
  have hgraph : ((phi : HalfLineSpace), closedHalfLineHamiltonian barrier q phi) ∈
      (halfLineCoreHamiltonian barrier q).graph.topologicalClosure := by
    rw [(halfLineCoreHamiltonian_closable barrier q).graph_closure_eq_closure_graph]
    exact (closedHalfLineHamiltonian barrier q).mem_graph phi
  apply closure_minimal (t := {r : HalfLineSpace × HalfLineSpace |
      @inner ℂ HalfLineSpace _ w r.1 = @inner ℂ HalfLineSpace _ u r.2})
      ?_ hclosed hgraph
  intro r hr
  obtain ⟨v, hv, hHv⟩ := ((halfLineCoreHamiltonian barrier q).mem_graph_iff).mp hr
  change @inner ℂ HalfLineSpace _ w r.1 = @inner ℂ HalfLineSpace _ u r.2
  rw [← hv, ← hHv]
  exact hcore v

/-- A weak core equation implies membership in the actual Hamiltonian graph.
No operator-domain membership is included in the hypothesis. -/
theorem closedHalfLineHamiltonian_graph_of_core_pairing
    (barrier : DirichletFamily) (q : ℝ) (u w : HalfLineSpace)
    (hcore : ∀ phi : (halfLineCoreHamiltonian barrier q).domain,
      @inner ℂ HalfLineSpace _ w phi =
        @inner ℂ HalfLineSpace _ u (halfLineCoreHamiltonian barrier q phi)) :
    (u, w) ∈ (closedHalfLineHamiltonian barrier q).graph := by
  let H := closedHalfLineHamiltonian barrier q
  have hpair (phi : H.domain) :
      @inner ℂ HalfLineSpace _ w phi = @inner ℂ HalfLineSpace _ u (H phi) :=
    core_pairing_extends_to_closed barrier q u w hcore phi
  have hu : u ∈ H.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists u ⟨w, hpair⟩
  have hHu : H.adjoint ⟨u, hu⟩ = w :=
    LinearPMap.adjoint_apply_eq (closedHalfLineHamiltonian_dense_domain barrier q)
      ⟨u, hu⟩ hpair
  have hself : H.adjoint = H :=
    LinearPMap.isSelfAdjoint_def.mp (closedHalfLineHamiltonian_selfAdjoint barrier q)
  have huH : u ∈ H.domain := by simpa only [hself] using hu
  have hHuH : H ⟨u, huH⟩ = w := by
    have hle : H.adjoint ≤ H := le_of_eq hself
    exact (hle.2 rfl).symm.trans hHu
  exact H.mem_graph_iff.mpr ⟨⟨u, huH⟩, rfl, hHuH⟩

/-- An L² weak solution of `(H-z)u=f`, tested only against the concrete core,
is the actual bounded resolvent value. This applies before knowing `u ∈ D(H)`.
-/
theorem halfLineResolvent_eq_of_core_pairing
    (barrier : DirichletFamily) (q : ℝ) (z : ℂ) (hz : z.im ≠ 0) (f u : HalfLineSpace)
    (hcore : ∀ phi : (halfLineCoreHamiltonian barrier q).domain,
      @inner ℂ HalfLineSpace _ (z • u + f) phi =
        @inner ℂ HalfLineSpace _ u (halfLineCoreHamiltonian barrier q phi)) :
    halfLineResolvent barrier q z hz f = u := by
  have hg := closedHalfLineHamiltonian_graph_of_core_pairing barrier q u (z • u + f) hcore
  obtain ⟨v, hv, hHv⟩ := ((closedHalfLineHamiltonian barrier q).mem_graph_iff).mp hg
  have heq : closedHalfLineHamiltonian barrier q v - z • (v : HalfLineSpace) = f := by
    rw [hv, hHv]
    module
  exact (halfLineResolvent_unique barrier q z hz f v heq).trans hv

end ABCFormal.MovingEvolution
