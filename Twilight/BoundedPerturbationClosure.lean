import Twilight.HalfLineRealization
import Mathlib.Topology.Homeomorph.Defs

/-!
# Graph closure and bounded perturbations

A continuous graph shear proves that adding a bounded everywhere-defined
operator commutes with taking the closure of a closable operator. The final
identity applies this to the concrete square-barrier Dirichlet realization.
No self-adjointness assertion is assumed.
-/

noncomputable section
namespace Twilight
open Set
open scoped Topology

section General
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- The invertible continuous shear that adds the bounded perturbation to a graph. -/
def boundedGraphShift (B : E →L[𝕜] F) : (E × F) ≃ₜ (E × F) where
  toFun p := (p.1, B p.1 + p.2)
  invFun p := (p.1, p.2 - B p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk ((B.continuous.comp continuous_fst).add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (B.continuous.comp continuous_fst))

theorem boundedGraphShift_image_graph (B : E →L[𝕜] F) (A : E →ₗ.[𝕜] F) :
    boundedGraphShift B '' (A.graph : Set (E × F)) =
      ((B.toLinearMap +ᵥ A).graph : Set (E × F)) := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, hAu⟩ := A.mem_graph_iff.mp hy
    apply (B.toLinearMap +ᵥ A).mem_graph_iff.mpr
    refine ⟨u, hu, ?_⟩
    change B (u : E) + A u = B y.1 + y.2
    rw [hu, hAu]
  · intro hp
    obtain ⟨u, hu, hAu⟩ := (B.toLinearMap +ᵥ A).mem_graph_iff.mp hp
    refine ⟨((u : E), A u), A.mem_graph u, ?_⟩
    change ((u : E), B (u : E) + A u) = p
    exact Prod.ext hu hAu

/-- The equality is established directly at the level of closed graphs. -/
theorem boundedPerturbation_graph_closure (B : E →L[𝕜] F) (A : E →ₗ.[𝕜] F)
    (hA : A.IsClosable) :
    (B.toLinearMap +ᵥ A).graph.topologicalClosure = (B.toLinearMap +ᵥ A.closure).graph := by
  have hgraph : closure (A.graph : Set (E × F)) = (A.closure.graph : Set (E × F)) := by
    simpa only [Submodule.topologicalClosure_coe] using
      congrArg (fun S : Submodule 𝕜 (E × F) => (S : Set (E × F)))
        hA.graph_closure_eq_closure_graph
  apply SetLike.ext'
  change closure ((B.toLinearMap +ᵥ A).graph : Set (E × F)) = _
  rw [← boundedGraphShift_image_graph B A, ← (boundedGraphShift B).image_closure,
    hgraph, boundedGraphShift_image_graph B A.closure]

/-- Bounded continuous perturbations preserve closability. -/
theorem boundedPerturbation_closable (B : E →L[𝕜] F) (A : E →ₗ.[𝕜] F)
    (hA : A.IsClosable) : (B.toLinearMap +ᵥ A).IsClosable :=
  ⟨B.toLinearMap +ᵥ A.closure, boundedPerturbation_graph_closure B A hA⟩

/-- Taking the actual operator graph closure commutes with bounded perturbation. -/
theorem boundedPerturbation_closure (B : E →L[𝕜] F) (A : E →ₗ.[𝕜] F)
    (hA : A.IsClosable) :
    (B.toLinearMap +ᵥ A).closure = B.toLinearMap +ᵥ A.closure := by
  apply LinearPMap.eq_of_eq_graph
  rw [← (boundedPerturbation_closable B A hA).graph_closure_eq_closure_graph]
  exact boundedPerturbation_graph_closure B A hA

end General

end Twilight
