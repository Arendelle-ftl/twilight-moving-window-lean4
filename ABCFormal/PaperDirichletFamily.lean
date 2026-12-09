import ABCFormal.PaperGreen
import ABCFormal.MovingUnitaryStoneBoundary
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! The same unitary group and Stone inversion for every real bounded
Dirichlet potential. For a nonnegative operator the two off-axis resolvents
coalesce locally uniformly below zero. -/
noncomputable section
namespace ABCFormal.PaperDirichletFamily
open Complex MeasureTheory Set Filter Twilight MovingEvolution
open scoped Topology ENNReal
set_option maxHeartbeats 900000

theorem hamiltonian_eq {V : ℝ → ℝ} (hv : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure)
    (q : ℝ) : closedHalfLineHamiltonian (DirichletFamily.fixed V hv) q =
      PaperGreen.hamiltonian V hv := closedHalfLineHamiltonian_eq _ _

theorem resolvent_eq_of_graph {V : ℝ → ℝ} (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    {z : ℂ} (hz : z.im ≠ 0) {f u : HalfLineSpace}
    (h : (u,z • u + f) ∈ (PaperGreen.hamiltonian V hv).graph) :
    halfLineResolvent (DirichletFamily.fixed V hv) 0 z hz f = u := by
  rw [← hamiltonian_eq hv 0] at h
  obtain ⟨v,hv',hH⟩ := ((closedHalfLineHamiltonian (DirichletFamily.fixed V hv) 0).mem_graph_iff).mp h
  exact (halfLineResolvent_unique _ _ z hz f v (by rw [hv',hH]; module)).trans hv'

theorem left_resolvent_bound (B : DirichletFamily) (q : ℝ)
    (hpos : ∀ u : (closedHalfLineHamiltonian B q).domain,
      0 ≤ (@inner ℂ HalfLineSpace _ (u : HalfLineSpace) (closedHalfLineHamiltonian B q u)).re)
    {z : ℂ} (hz : z.im ≠ 0) (hneg : z.re < 0) :
    ‖halfLineResolvent B q z hz‖ ≤ 1 / (-z.re) := by
  have zpos : 0 < -z.re := neg_pos.mpr hneg
  apply ContinuousLinearMap.opNorm_le_bound _ (one_div_nonneg.mpr zpos.le)
  intro f
  let u := halfLineResolventDomain B q z hz f
  have h0 := hpos u
  have he := halfLineResolvent_equation B q z hz f
  change closedHalfLineHamiltonian B q u-z • (u : HalfLineSpace)=f at he
  have hI := congrArg (fun y : HalfLineSpace => (@inner ℂ HalfLineSpace _ (u:HalfLineSpace) y).re) he
  simp only [inner_sub_right,inner_smul_right, Complex.sub_re, Complex.mul_re] at hI
  have hi0 : (@inner ℂ HalfLineSpace _ (u:HalfLineSpace) (u:HalfLineSpace)).im = 0 := inner_self_im (𝕜:=ℂ) _
  have hre : (@inner ℂ HalfLineSpace _ (u:HalfLineSpace) (u:HalfLineSpace)).re = ‖(u:HalfLineSpace)‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  rw [hi0,hre,mul_zero,sub_zero] at hI
  have hB := (Complex.re_le_norm (@inner ℂ HalfLineSpace _ (u:HalfLineSpace) f)).trans
    (norm_inner_le_norm (𝕜:=ℂ) (u:HalfLineSpace) f)
  change ‖(u:HalfLineSpace)‖ ≤ _
  by_cases h : ‖(u:HalfLineSpace)‖ = 0
  · rw [h]; positivity
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (neg_pos.mpr hneg)]
  apply le_of_mul_le_mul_left (a:=‖(u:HalfLineSpace)‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  nlinarith only [h0,hI,hB]

/-- The actual upper-minus-lower jump below the continuum. -/
theorem negative_jump_bound (B : DirichletFamily) (q : ℝ)
    (hpos : ∀ u : (closedHalfLineHamiltonian B q).domain,
      0 ≤ (@inner ℂ HalfLineSpace _ (u : HalfLineSpace) (closedHalfLineHamiltonian B q u)).re)
    (f g : HalfLineSpace) {E η : ℝ} (hE : E<0) (hη : 0<η) :
    ‖scalarJump B q f g E η‖ ≤ ‖g‖ * (2*η*((1/(-E))*(1/(-E)))) * ‖f‖ := by
  let z := (E:ℂ)+(η:ℂ)*I
  let w := (E:ℂ)-(η:ℂ)*I
  have hz : z.im ≠ 0 := by simpa [z] using hη.ne'
  have hw : w.im ≠ 0 := by simpa [w] using hη.ne'
  have hnz := left_resolvent_bound B q hpos hz (by simpa [z] using hE)
  have hnw := left_resolvent_bound B q hpos hw (by simpa [w] using hE)
  have hzwn : ‖z-w‖ = 2*η := by
    have : z-w=((2*η:ℝ):ℂ)*I := by dsimp [z,w]; push_cast; ring
    rw [this,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  let Rp := halfLineResolvent B q z hz
  let Rm := halfLineResolvent B q w hw
  have hj : actualResolventJump B q E η f = (z-w) • (Rp (Rm f)) := by
    change (totalHalfLineResolvent B q z-totalHalfLineResolvent B q w) f=_
    rw [totalHalfLineResolvent_of_nonreal _ _ _ hz,totalHalfLineResolvent_of_nonreal _ _ _ hw,
      halfLineResolvent_identity _ _ _ _ hz hw]
    rfl
  have Epos : 0 ≤ 1 / (-E) := one_div_nonneg.mpr (neg_nonneg.mpr hE.le)
  have hp : ‖Rp (Rm f)‖ ≤ (1/(-E))*‖Rm f‖ := (Rp.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by simpa only [Rp,z,add_re,mul_I_re,ofReal_im,neg_zero,add_zero,ofReal_re] using hnz)
      (norm_nonneg _))
  have hm : ‖Rm f‖ ≤ (1/(-E))*‖f‖ := (Rm.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by simpa only [Rm,w,sub_re,mul_I_re,ofReal_im,neg_zero,sub_zero,ofReal_re] using hnw)
      (norm_nonneg _))
  have hboth := hp.trans (mul_le_mul_of_nonneg_left hm Epos)
  calc
    _ ≤ ‖g‖ * ‖actualResolventJump B q E η f‖ := norm_inner_le_norm (𝕜:=ℂ) _ _
    _ = ‖g‖ * ((2*η)*‖Rp (Rm f)‖) := by rw [hj,norm_smul,hzwn]
    _ ≤ ‖g‖ * ((2*η)*((1/(-E))*((1/(-E))*‖f‖))) := by gcongr
    _ = _ := by ring

/-- It suffices to verify the joint boundary limit at nonnegative energies.
The hypothesis includes energies approaching zero from either side. -/
theorem positive_stone (B : DirichletFamily) (q : ℝ)
    (hpos : ∀ u : (closedHalfLineHamiltonian B q).domain,
      0 ≤ (@inner ℂ HalfLineSpace _ (u : HalfLineSpace) (closedHalfLineHamiltonian B q u)).re)
    (f g : HalfLineSpace) {J : ℝ → ℂ} (cJ : Continuous J) (hJ : Integrable J)
    (zero : ∀ E < 0, J E = 0)
    (pos : ∀ E, 0 ≤ E → Tendsto
      (fun v : ℕ × ℝ => scalarJump B q f g v.2 (stoneHeight v.1))
      (atTop ×ˢ 𝓝 E) (𝓝 (J E))) (t : ℝ) :
    @inner ℂ _ _ g (halfLineUnitaryEvolution B q t f) = (1/(2*(Real.pi:ℂ)*I)) *
      ∫ E : ℝ, Complex.exp (-I*(E:ℂ)*(t:ℂ))*J E := by
  let A := fun (j : ℕ) (e : ℝ) => scalarJump B q f g e (stoneHeight j)
  have allE (E : ℝ) : Tendsto (fun v : ℕ × ℝ => A v.1 v.2) (atTop ×ˢ 𝓝 E) (𝓝 (J E)) := by
    rcases le_or_gt 0 E with h|h
    · exact pos E h
    rw [zero E h,tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun v : ℕ × ℝ => stoneHeight v.1) (atTop ×ˢ 𝓝 E) (𝓝 0) :=
      stoneHeight_zero.comp tendsto_fst
    have he : Tendsto (fun v : ℕ × ℝ => 1/(-v.2)) (atTop ×ˢ 𝓝 E) (𝓝 (1/(-E))) :=
      tendsto_const_nhds.div tendsto_snd.neg (neg_ne_zero.mpr h.ne)
    have hh := (((ht.const_mul 2).mul (he.mul he)).const_mul ‖g‖).mul_const ‖f‖
    simp only [mul_zero,zero_mul] at hh
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hh
    filter_upwards [(tendsto_snd (f:=atTop (α:=ℕ)) (g:=𝓝 E)).eventually (gt_mem_nhds h)] with v hv
    exact negative_jump_bound B q hpos f g hv (stoneHeight_pos _)
  have loc : TendstoLocallyUniformly A J atTop := by
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro E
    exact tendsto_uniformity_iff_dist_tendsto_zero.mpr (by
      simpa using (((cJ.tendsto E).comp tendsto_snd).dist (allE E)))
  apply evolution_eq_boundary_jump B q f g J hJ _ _ t
  · intro R
    obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (cJ.continuousOn (s:=Icc (-R) R))
    have uni := tendstoLocallyUniformly_iff_forall_isCompact.mp loc (Icc (-R) R) isCompact_Icc
    refine ⟨M+1,?_⟩
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp uni) 1 zero_lt_one] with j hj
    intro E hE
    have hd := hj E (abs_le.mp hE)
    have h := norm_sub_norm_le (A j E) (J E)
    have hh := hm E (abs_le.mp hE)
    simp only [dist_eq_norm] at hd
    change ‖A j E‖ ≤ _
    rw [norm_sub_rev] at h
    linarith
  · intro E
    exact (tendstoLocallyUniformlyOn_univ.mpr loc).tendsto_at (mem_univ E)

end ABCFormal.PaperDirichletFamily
