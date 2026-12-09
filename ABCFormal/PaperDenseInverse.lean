import ABCFormal.OperatorResolvent

/-! Extension of a uniformly bounded Green solution from compact sources
to the inverse of the whole closed operator at a real spectral parameter. -/
noncomputable section
namespace ABCFormal.PaperDenseInverse
open Set Filter Complex Twilight ABCFormal.OperatorResolvent MeasureTheory
open scoped Topology

theorem inverse_of_core_estimate (A : Realization HalfLineSpace) (e : ℝ) (C : ℝ) (hC : 0<C)
    (core : ∀ (f : ℝ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f),
      let F := (hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) hc).toLp f
      ∃ u : HalfLineSpace, (u,(e:ℂ) • u+F) ∈ A.op.graph ∧ ‖u‖ ≤ C*‖F‖) :
    ∃ R : HalfLineSpace →L[ℂ] HalfLineSpace, ‖R‖ ≤ C ∧
      ∀ f u : HalfLineSpace, (u,(e:ℂ) • u+f) ∈ A.op.graph ↔ u=R f := by
  let S := nonrealShiftHamiltonian A (e:ℂ)
  have symm : A.op.IsFormalAdjoint A.op := by
    have h := LinearPMap.adjoint_isFormalAdjoint A.selfAdjoint.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp A.selfAdjoint] at h
  have bound (v : A.op.domain) : ‖(v:HalfLineSpace)‖ ≤ C*‖S v‖ := by
    let good := {f : HalfLineSpace | ‖@inner ℂ HalfLineSpace _ (v:HalfLineSpace) f‖ ≤ C*‖S v‖*‖f‖}
    have hgood : IsClosed good :=
      isClosed_le ((innerSL ℂ (v:HalfLineSpace)).continuous.norm) (continuous_const.mul continuous_norm)
    have hd : (dirichletCoreOperator.domain : Set HalfLineSpace) ⊆ good := by
      intro f hf
      obtain ⟨g,cg,hg,_,eqg,_⟩ := dirichletCoreOperator_spec ⟨f,hf⟩
      let hg2 : MemLp g 2 halfLineMeasure := cg.continuous.memLp_of_hasCompactSupport hg
      have eqF : hg2.toLp g=f := Lp.ext (hg2.coeFn_toLp.trans eqg.symm)
      obtain ⟨u,hu,huB⟩ := core g cg.continuous hg
      change (u,(e:ℂ) • u+hg2.toLp g) ∈ A.op.graph at hu
      change ‖u‖ ≤ C*‖hg2.toLp g‖ at huB
      rw [eqF] at hu huB
      obtain ⟨w,hw,hHw⟩ := A.op.mem_graph_iff.mp hu
      change ‖@inner ℂ _ _ (v:HalfLineSpace) f‖ ≤ _
      have hpair : @inner ℂ _ _ (v:HalfLineSpace) f = @inner ℂ _ _ (S v) u := by
        have H := symm v w
        rw [hHw,inner_add_right,inner_smul_right,hw] at H
        change _ = @inner ℂ _ _ (nonrealShiftHamiltonian A (e:ℂ) v) u
        rw [shift_apply_domain A (e:ℂ) v,inner_sub_left,inner_smul_left]
        simp only [Complex.conj_ofReal] at *
        linear_combination -H
      rw [hpair]
      calc
        _ ≤ ‖S v‖*‖u‖ := norm_inner_le_norm (𝕜:=ℂ) _ _
        _ ≤ ‖S v‖*(C*‖f‖) := mul_le_mul_of_nonneg_left huB (norm_nonneg _)
        _ = _ := by ring
    have hh := closure_minimal hd hgood (dirichletCoreOperator_dense_domain (v:HalfLineSpace))
    change ‖@inner ℂ HalfLineSpace _ (v:HalfLineSpace) (v:HalfLineSpace)‖ ≤ C*‖S v‖*‖(v:HalfLineSpace)‖ at hh
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_two] at hh
    rcases (norm_nonneg (v:HalfLineSpace)).eq_or_lt with hv|hv
    · rw [←hv]; exact mul_nonneg hC.le (norm_nonneg _)
    · exact le_of_mul_le_mul_right hh hv
  have hB : ShiftBound A (e:ℂ) C⁻¹ := by
    intro x
    simpa [S,one_div] using bound x
  have bij : Function.Bijective S.toFun := ⟨shift_injective _ hB,shift_surjective _ (inv_pos.mpr hC) hB (by simpa using hB)⟩
  let D := (LinearEquiv.ofBijective S.toFun bij).symm
  have eq (f : HalfLineSpace) : S (D f)=f := (LinearEquiv.ofBijective S.toFun bij).apply_symm_apply f
  let L := A.op.domain.subtype.comp D.toLinearMap
  have hb (f : HalfLineSpace) : ‖L f‖ ≤ C*‖f‖ := by
    have hh := bound (D f)
    rwa [eq] at hh
  let R := L.mkContinuous C hb
  refine ⟨R,LinearMap.mkContinuous_norm_le _ hC.le _,?_⟩
  intro f u
  constructor
  · intro hu
    obtain ⟨x,hx,hHx⟩ := A.op.mem_graph_iff.mp hu
    have hSf : S x=f := by
      rw [show S x = A.op x-(e:ℂ) • (x:HalfLineSpace) from nonrealShiftHamiltonian_apply ..,
        hHx,hx,add_sub_cancel_left]
    have hD : x=D f := bij.1 (hSf.trans (eq f).symm)
    exact hx.symm.trans (congrArg (fun y : A.op.domain => (y:HalfLineSpace)) hD)
  · rintro rfl
    refine A.op.mem_graph_iff.mpr ⟨D f,rfl,?_⟩
    have he := eq f
    change nonrealShiftHamiltonian A (e:ℂ) (D f) = f at he
    rw [shift_apply_domain A (e:ℂ) (D f)] at he
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm ..)

end ABCFormal.PaperDenseInverse
