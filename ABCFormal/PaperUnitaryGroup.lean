import ABCFormal.MovingUnitarySchrodinger
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Group law, unitarity and exact generator domain of the constructed
strong limit. The Hamiltonian can be any bounded real Dirichlet perturbation. -/
noncomputable section
namespace ABCFormal.MovingEvolution
open NormedSpace Complex Set Filter Twilight
open scoped Topology

theorem unitary_time_add (B : DirichletFamily) (q s t : ℝ) :
    halfLineUnitaryEvolution B q (s+t) =
      (halfLineUnitaryEvolution B q s)*(halfLineUnitaryEvolution B q t) := by
  apply ContinuousLinearMap.ext
  intro u
  let U := halfLineUnitaryEvolution B q
  let A := integerYosidaFlow B q
  have group_n (n : ℕ) : A n (s+t) u=A n s (A n t u) :=
    DFunLike.congr_fun (boundedHamiltonianFlow_time_add (integerYosidaHamiltonian B q n) s t) u
  have limit (r : ℝ) (v : HalfLineSpace) : Tendsto (fun n => A n r v) atTop (𝓝 (U r v)) :=
    integerYosidaFlow_tendsto B q r v
  have d : Tendsto (fun n => A n s (A n t u)-A n s (U t u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← map_sub,A,integerYosidaFlow_norm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (limit t u)
  have e := d.add (limit s (U t u))
  simp only [sub_add_cancel,zero_add] at e
  change U (s+t) u=U s (U t u)
  exact tendsto_nhds_unique (l:=atTop (α:=ℕ)) ((limit (s+t) u).congr (fun n => group_n n)) e

theorem unitary_time (B : DirichletFamily) (q t : ℝ) :
    halfLineUnitaryEvolution B q t ∈ unitary (HalfLineSpace →L[ℂ] HalfLineSpace) := by
  let U := halfLineUnitaryEvolution B q
  have L : U t*U (-t)=1 := by rw [←unitary_time_add]; simp
  have R : U (-t)*U t=1 := by rw [←unitary_time_add]; simp
  let e : (HalfLineSpace →L[ℂ] HalfLineSpace)ˣ := ⟨U t,U (-t),L,R⟩
  exact IsUnit.mem_unitary_of_star_mul_self (show IsUnit (U t) from ⟨e,rfl⟩)
    ((U t).norm_map_iff_adjoint_comp_self.mp (halfLineUnitaryEvolution_norm B q t))

/-- The adjoint domain argument identifies every differentiable orbit at zero,
including the converse to the strong derivative equation on the domain. -/
theorem unitary_generator_graph (B : DirichletFamily) (q : ℝ) (u v : HalfLineSpace) :
    HasDerivAt (fun t : ℝ => halfLineUnitaryEvolution B q t u) v 0 ↔
      (u,I • v) ∈ (closedHalfLineHamiltonian B q).graph := by
  let H := closedHalfLineHamiltonian B q
  let U := halfLineUnitaryEvolution B q
  constructor
  · intro d
    have dual (t : ℝ) (g : HalfLineSpace) :
        @inner ℂ HalfLineSpace _ (U t u) g = @inner ℂ HalfLineSpace _ u (U (-t) g) := by
      have h := ContinuousLinearMap.inner_map_map_of_mem_unitary (unitary_time B q t) u (U (-t) g)
      have one : U t (U (-t) g)=g := by
        change (U t*U (-t)) g=g
        rw [← unitary_time_add]; simp
      change @inner ℂ _ _ (U t u) (U t (U (-t) g)) = _ at h
      rwa [one] at h
    have hp (g : H.domain) : @inner ℂ HalfLineSpace _ (I • v) g = @inner ℂ HalfLineSpace _ u (H g) := by
      have dg := (halfLineUnitaryEvolution_hasDerivAt B q (-(0:ℝ)) g).scomp 0 (hasDerivAt_neg (0:ℝ))
      have dl := d.inner ℂ (hasDerivAt_const (0:ℝ) (g:HalfLineSpace))
      have dr := (hasDerivAt_const (0:ℝ) u).inner ℂ dg
      have eqf : (fun t : ℝ => @inner ℂ _ _ (U t u) (g:HalfLineSpace)) =
        (fun t : ℝ => @inner ℂ _ _ u (U (-t) g)) := funext (fun t => dual t g)
      change HasDerivAt (fun t : ℝ => @inner ℂ _ _ (U t u) (g:HalfLineSpace)) _ 0 at dl
      rw [eqf] at dl
      have E := dl.unique dr
      simp [H,inner_smul_right,inner_smul_left] at E ⊢
      rw [E]
      rw [←mul_assoc,I_mul_I,neg_one_mul,neg_neg]
    have adj := LinearPMap.mem_adjoint_domain_of_exists u ⟨I • v,hp⟩
    have value := LinearPMap.adjoint_apply_eq (closedHalfLineHamiltonian_dense_domain B q) ⟨u,adj⟩ hp
    have he : H.adjoint=H := LinearPMap.isSelfAdjoint_def.mp (closedHalfLineHamiltonian_selfAdjoint B q)
    have hgraph : (u,I • v) ∈ H.adjoint.graph := H.adjoint.mem_graph_iff.mpr ⟨⟨u,adj⟩,rfl,value⟩
    rwa [he] at hgraph
  · intro h
    obtain ⟨w,hw,hHw⟩ := H.mem_graph_iff.mp h
    have d := halfLineUnitaryEvolution_hasDerivAt B q 0 w
    change H w = I • v at hHw
    change (w:HalfLineSpace)=u at hw
    simp only [halfLineUnitaryEvolution_zero,one_apply_eq_self] at d
    change HasDerivAt _ (-I • H w) 0 at d
    simpa only [hw,hHw,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul] using d

end ABCFormal.MovingEvolution
