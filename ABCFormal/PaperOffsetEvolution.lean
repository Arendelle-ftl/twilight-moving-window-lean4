import ABCFormal.PaperGreen

/-! Locating the lower spectral edge of the offset model at the level of the
closed Dirichlet operator. Every real energy below the exterior floor is in
its resolvent set. The inverse estimate uses the distance to the floor. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Twilight MeasureTheory Set Filter Complex
open scoped ENNReal Topology

/-- Potential in the translated energy coordinate w = E+s². -/
def shiftedPotential (s q L x : ℝ) := if x < 1 then s^2 else
  if x < 1+L then q^2+s^2 else 0

theorem shiftedPotential_nonnegative (s q L x : ℝ) : 0 ≤ shiftedPotential s q L x := by
  unfold shiftedPotential
  split_ifs <;> positivity

theorem shiftedPotential_bounded (s q L : ℝ) :
    MemLp (fun x => (shiftedPotential s q L x : ℂ)) ∞ halfLineMeasure := by
  have hm : Measurable (shiftedPotential s q L) := by
    exact measurable_const.ite measurableSet_Iio
      (measurable_const.ite measurableSet_Iio measurable_const)
  apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    (q^2+s^2)
  apply Eventually.of_forall
  intro x
  change ‖(shiftedPotential s q L x:ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (shiftedPotential_nonnegative s q L x)]
  unfold shiftedPotential
  split_ifs <;> nlinarith [sq_nonneg q,sq_nonneg s]

/-- Dirichlet operator referred to the exterior floor, thus H+s² in the
energy convention with zero in the well. -/
def shiftedHamiltonian (s q L : ℝ) :=
  PaperGreen.hamiltonian (shiftedPotential s q L) (shiftedPotential_bounded s q L)

theorem shiftedHamiltonian_selfAdjoint (s q L : ℝ) : IsSelfAdjoint (shiftedHamiltonian s q L) :=
  PaperGreen.hamiltonian_selfAdjoint .. 

private theorem shifted_closed (s q L : ℝ) : (shiftedHamiltonian s q L).IsClosed := by
  rw [shiftedHamiltonian,PaperGreen.hamiltonian_eq_closure]
  apply LinearPMap.IsClosable.closure_isClosed
  apply boundedPerturbation_closable
  have hfree : halfLineCoreHamiltonian 0 0 = dirichletCoreOperator := by
    simp [halfLineCoreHamiltonian,halfLinePotential]
  exact hfree ▸ halfLineCoreHamiltonian_closable 0 0

theorem shiftedHamiltonian_nonnegative (s q L : ℝ) (u : (shiftedHamiltonian s q L).domain) :
    0 ≤ (@inner ℂ HalfLineSpace _ (u : HalfLineSpace) (shiftedHamiltonian s q L u)).re :=
  PaperGreen.hamiltonian_nonnegative _ _ (.of_forall (shiftedPotential_nonnegative s q L)) u

private def shift (H : HalfLineSpace →ₗ.[ℂ] HalfLineSpace) (w : ℝ) :
    HalfLineSpace →ₗ.[ℂ] HalfLineSpace :=
  (-((w:ℝ):ℂ) • (LinearMap.id : HalfLineSpace →ₗ[ℂ] HalfLineSpace)) +ᵥ H

private theorem shift_apply (H : HalfLineSpace →ₗ.[ℂ] HalfLineSpace) (w : ℝ) (u : H.domain) :
    shift H w u = H u - (w:ℂ) • (u:HalfLineSpace) := by
  change (-((w:ℝ):ℂ)) • (u:HalfLineSpace) + H u = _
  simp [sub_eq_add_neg,add_comm]

private theorem shift_bound (s q L : ℝ) {w : ℝ} (hw : w<0) (u : (shiftedHamiltonian s q L).domain) :
    ‖(u:HalfLineSpace)‖ ≤ 1/(-w)*‖shift (shiftedHamiltonian s q L) w u‖ := by
  let H := shiftedHamiltonian s q L
  have hSelf : (@inner ℂ HalfLineSpace _ (u:HalfLineSpace) (u:HalfLineSpace)).re = ‖(u:HalfLineSpace)‖^2 :=
    (norm_sq_eq_re_inner (𝕜:=ℂ) (u:HalfLineSpace)).symm
  have he : (@inner ℂ HalfLineSpace _ u (shift H w u)).re =
      (@inner ℂ HalfLineSpace _ u (H u)).re - w*‖(u:HalfLineSpace)‖^2 := by
    rw [shift_apply,inner_sub_right,inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul,
      hSelf]
  have hB := (Complex.re_le_norm (@inner ℂ HalfLineSpace _ u (shift H w u))).trans
    (norm_inner_le_norm (𝕜:=ℂ) (u:HalfLineSpace) (shift H w u))
  rw [he] at hB
  have h0 := shiftedHamiltonian_nonnegative s q L u
  have h1 : ‖(u:HalfLineSpace)‖*(-w) ≤ ‖shift H w u‖ := by
    by_cases hu : ‖(u:HalfLineSpace)‖ = 0
    · simp [hu]
    apply (le_of_mul_le_mul_left (a:=‖(u:HalfLineSpace)‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)))
    change 0 ≤ (@inner ℂ HalfLineSpace _ u (H u)).re at h0
    nlinarith only [h0,hB]
  have h := (le_div_iff₀ (neg_pos.mpr hw)).mpr h1
  simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using h

private theorem shift_range_closed (s q L : ℝ) {w : ℝ} (hw : w<0) :
    IsClosed (range (shift (shiftedHamiltonian s q L) w)) := by
  let H := shiftedHamiltonian s q L
  let S := shift H w
  apply IsSeqClosed.isClosed
  intro v y hv hlim
  choose u hu using hv
  have hdist (m n : ℕ) : dist (u m:HalfLineSpace) (u n:HalfLineSpace) ≤ 1/(-w)*dist (v m) (v n) := by
    have h := shift_bound s q L hw (u m-u n)
    change ‖(u m:HalfLineSpace)-(u n:HalfLineSpace)‖ ≤ _*‖S.toFun (u m-u n)‖ at h
    rw [map_sub] at h
    simpa only [dist_eq_norm,show ∀ n,S.toFun (u n)=v n from hu] using h
  have hC : CauchySeq (fun n => (u n:HalfLineSpace)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε*(-w)) (mul_pos hε (neg_pos.mpr hw))
    refine ⟨N,fun m hm n hn => (hdist m n).trans_lt ?_⟩
    convert mul_lt_mul_of_pos_left (hN m hm n hn) (one_div_pos.mpr (neg_pos.mpr hw)) using 1
    field_simp [hw.ne]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hC
  have he (n : ℕ) : H (u n) = v n + (w:ℂ) • (u n:HalfLineSpace) :=
    sub_eq_iff_eq_add.mp ((shift_apply H w (u n)).symm.trans (hu n))
  have hh : Tendsto (fun n => H (u n)) atTop (𝓝 (y+(w:ℂ) • x)) := by
    simpa only [he] using hlim.add (hx.const_smul (w:ℂ))
  have hgraph := (shifted_closed s q L).mem_of_tendsto (hx.prodMk_nhds hh)
    (.of_forall (fun n => H.mem_graph (u n)))
  obtain ⟨u,hu,hHu⟩ := H.mem_graph_iff.mp hgraph
  exact ⟨u,by rw [shift_apply,hu,hHu,add_sub_cancel_right]⟩

/-- For every negative shifted energy the resolvent equation has precisely
one solution for every source, with inverse norm bounded by the reciprocal
distance to the exterior floor. In particular there is no negative
eigenvalue or omitted negative continuum in this coordinate. -/
theorem below_floor_resolvent (s q L : ℝ) {w : ℝ} (hw : w<0) :
    let H := shiftedHamiltonian s q L
    ∀ f : HalfLineSpace, ∃! u : H.domain, H u - (w:ℂ) • (u:HalfLineSpace) = f ∧
      ‖(u:HalfLineSpace)‖ ≤ (1/(-w))*‖f‖ := by
  let H := shiftedHamiltonian s q L
  let S := shift H w
  let R := LinearMap.range S.toFun
  have hself := shiftedHamiltonian_selfAdjoint s q L
  have orth : Rᗮ=⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    have pair (u : H.domain) :
        @inner ℂ HalfLineSpace _ ((w:ℂ) • y) u = @inner ℂ HalfLineSpace _ y (H u) := by
      have h := inner_eq_zero_symm.mp ((R.mem_orthogonal y).mp hy (S u) ⟨u,rfl⟩)
      rw [show S u=H u-(w:ℂ) • (u:HalfLineSpace) from shift_apply H w u,
        inner_sub_right,inner_smul_right] at h
      rw [inner_smul_left,Complex.conj_ofReal]
      exact (sub_eq_zero.mp h).symm
    have hD := LinearPMap.mem_adjoint_domain_of_exists (T:=H) y ⟨(w:ℂ) • y,pair⟩
    have hA := LinearPMap.adjoint_apply_eq hself.dense_domain ⟨y,hD⟩ pair
    have eqH : H.adjoint=H := LinearPMap.isSelfAdjoint_def.mp hself
    have hY : y∈H.domain := eqH ▸ hD
    have hHy : H ⟨y,hY⟩ = (w:ℂ) • y := ((le_of_eq eqH).2 rfl).symm.trans hA
    have h := shift_bound s q L hw ⟨y,hY⟩
    rw [shift_apply,hHy,sub_self,norm_zero,mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have dense : Dense (R : Set HalfLineSpace) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (Submodule.topologicalClosure_eq_top_iff.mpr orth)
  dsimp only
  intro f
  obtain ⟨u,hu⟩ := (closure_minimal (fun _ h => h) (shift_range_closed s q L hw) (dense f))
  have est := shift_bound s q L hw u
  refine ⟨u,⟨(shift_apply H w u).symm.trans hu,hu ▸ est⟩,?_⟩
  rintro v ⟨hv,-⟩
  change S.domain at v u
  have Hdiff := shift_bound s q L hw (v - u : S.domain)
  change ‖((v-u:S.domain):HalfLineSpace)‖ ≤ _*‖S.toFun (v-u)‖ at Hdiff
  have vEq : S.toFun v = f := (shift_apply H w v).trans hv
  have uEq : S.toFun u = f := hu
  rw [map_sub,vEq,uEq,sub_self,norm_zero,mul_zero] at Hdiff
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hdiff (norm_nonneg _))))

end ABCFormal.PaperOffset
