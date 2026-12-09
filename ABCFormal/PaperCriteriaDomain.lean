import ABCFormal.PaperCriteriaForm
import ABCFormal.ProfileCapResult
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Approximation of the positive cap mode in the Dirichlet form domain.
A cutoff in the *value* of the mode removes both spatial endpoints:
the mode vanishes at the wall and decays at infinity. The derivative of
the rescaled scalar cutoff is bounded independently of the cutoff scale. -/
noncomputable section
namespace ABCFormal.PaperCriteriaForm
open Filter Real Set MeasureTheory Function ProfilePoleCap
open scoped Topology Interval ENNReal

private def mask (y : ℝ) := y * smoothTransition (y-1)
private theorem mask_smooth : ContDiff ℝ 1 mask :=
  contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
private theorem mask_zero {y : ℝ} (hy : y ≤ 1) : mask y = 0 := by
  simp [mask, smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy)]
private theorem mask_id {y : ℝ} (hy : 2 ≤ y) : mask y = y := by
  simp [mask, smoothTransition.one_of_one_le (show 1 ≤ y-1 by linarith)]
private theorem mask_deriv_id {y : ℝ} (hy : 2 < y) : deriv mask y = 1 := by
  refine ((hasDerivAt_id y).congr_of_eventuallyEq ?_).deriv
  filter_upwards [lt_mem_nhds hy] with t ht
  exact mask_id ht.le
private theorem mask_deriv_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ y, ‖deriv mask y‖ ≤ C := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((mask_smooth.continuous_deriv le_rfl).continuousOn (s := Icc 1 2))
  refine ⟨max 1 M, le_max_left .., fun y => ?_⟩
  by_cases h₁ : y < 1
  · have hz : mask =ᶠ[𝓝 y] fun _ => 0 := (gt_mem_nhds h₁).mono fun _ h => mask_zero h.le
    rw [(HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const y (0:ℝ)) hz).deriv, norm_zero]
    exact (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left ..)
  by_cases h₂ : 2 < y
  · rw [mask_deriv_id h₂, norm_one]
    exact le_max_left .. 
  exact (hM y ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩).trans (le_max_right ..)

private theorem l2_convergence {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} (hf : MemLp f 2 μ)
    (hF : ∀ n, MemLp (F n) 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (dom : ∀ n x, 0 < x → ‖F n x‖ ≤ C*‖f x‖)
    (lim : ∀ x, 0 < x → ∀ᶠ n : ℕ in atTop, F n x = f x) :
    Tendsto (fun n => (hF n).toLp _) atTop (𝓝 (hf.toLp f)) := by
  let d := fun n x => (F n x - f x)^2
  have he (n : ℕ) : ‖(hF n).toLp _ - hf.toLp f‖^2 = ∫ x, d n x ∂μ := by
    rw [mass_eq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hF n).toLp _) (hf.toLp _),
      (hF n).coeFn_toLp, hf.coeFn_toLp] with x hd h1 h2
    rw [hd, Pi.sub_apply, h1, h2]
  have hI : Tendsto (fun n => ∫ x, d n x ∂μ) atTop (𝓝 0) := by
    have hbound := hf.integrable_sq.const_mul ((C+1)^2)
    have hL := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=d) (f:=fun _ => (0:ℝ))
      (fun x => (C+1)^2 * (f x)^2) (fun n => ((hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable).pow 2) hbound
      (fun n => (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun x (hx : 0<x) => by
        have h₁ := (norm_sub_le (F n x) (f x)).trans (add_le_add_left (dom n x hx) _)
        have h₂ : ‖F n x-f x‖ ≤ (C+1)*‖f x‖ := by linarith
        have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).2 h₂
        change ‖(F n x-f x)^2‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hsq)
      ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun x hx =>
        (tendsto_const_nhds (x:=(0:ℝ))).congr' ((lim x hx).mono (fun n h => by simp [d,h])))
    simpa using hL
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hN : Tendsto (fun n => ‖(hF n).toLp _ - hf.toLp f‖^2) atTop (𝓝 0) :=
    hI.congr (fun n => (he n).symm)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (continuous_sqrt.tendsto _).comp hN

/-- The actual positive wall mode belongs to the closure of the
interior Dirichlet tests when its derivative is square-integrable and
its value tends to zero at infinity. -/
theorem positive_mode_mem_dirichletFormDomain {V u v : ℝ → ℝ} {E : ℝ}
    (s : CapState V E u v) (hdec : Tendsto u atTop (𝓝 0))
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (hu.toLp u, hv.toLp v) ∈ dirichletFormDomain := by
  let U := fun x : ℝ => ∫ y in (0:ℝ)..x, v y
  have dU (x : ℝ) : HasDerivAt U (v x) x := intervalIntegral.integral_hasDerivAt_right
    (s.cv.intervalIntegrable _ _) s.cv.aestronglyMeasurable.stronglyMeasurableAtFilter s.cv.continuousAt
  have hU : ContDiff ℝ 1 U := contDiff_one_iff_deriv.mpr ⟨fun x => (dU x).differentiableAt,
    (funext fun x => (dU x).deriv) ▸ s.cv⟩
  have ueq (x : ℝ) (hx : 0 ≤ x) : U x = u x := by
    have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := u) (f' := v)
      hx s.cu.continuousOn (fun t ht => s.du t ht.1) (s.cv.intervalIntegrable _ _)
    simpa [U,s.wall] using H
  let N := fun n : ℕ => (n:ℝ)+1
  have hN (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  let G := fun (n : ℕ) (x : ℝ) => mask (N n * U x) / N n
  let F := fun (n : ℕ) => (Ioi (0:ℝ)).indicator (G n)
  have hg (n : ℕ) : ContDiff ℝ 1 (G n) :=
    (mask_smooth.comp (contDiff_const.mul hU)).div_const _
  have heP (n : ℕ) {x : ℝ} (hx : 0 < x) : F n =ᶠ[𝓝 x] G n :=
    (lt_mem_nhds hx).mono fun y (hy : 0<y) => indicator_of_mem hy _
  have heZ (n : ℕ) {x : ℝ} (hx : x ≤ 0) : F n =ᶠ[𝓝 x] fun _ => 0 := by
    rcases hx.lt_or_eq with hn|rfl
    · filter_upwards [gt_mem_nhds hn] with y (hy : y < 0)
      exact indicator_of_notMem (not_lt.mpr hy.le) _
    · have cu := ((continuous_const (y:=N n)).mul hU.continuous).continuousAt (x:=0)
      have h0 : N n * U 0 < 1 := by simp [U]
      filter_upwards [cu.eventually (gt_mem_nhds h0)] with y hy
      change N n * U y < 1 at hy
      by_cases hyp : 0<y
      · simp [F,G,hyp,mask_zero (le_of_lt hy)]
      · simp [F,hyp]
  have hF (n : ℕ) : ContDiff ℝ 1 (F n) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : 0<x
    · exact (hg n).contDiffAt.congr_of_eventuallyEq (heP n hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (heZ n (le_of_not_gt hx))
  have hcompact (n : ℕ) : HasCompactSupport (F n) := by
    have hsmall := (hdec.const_mul (N n)).eventually_lt_const (by simp : N n * 0 < 1)
    obtain ⟨R,hR⟩ := eventually_atTop.mp hsmall
    apply (isCompact_Icc (a:=(0:ℝ)) (b:=R)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hp : 0<x := lt_of_not_ge (fun h => hx ((heZ n h).eq_of_nhds))
    refine ⟨hp.le, ?_⟩
    apply le_of_not_gt
    intro h
    have hy := hR x h.le
    exact hx (by simp [F,G,hp,ueq x hp.le,mask_zero hy.le])
  have hi (n : ℕ) : tsupport (F n) ⊆ Ioi 0 := by
    exact fun x hx => lt_of_not_ge (fun h => (notMem_tsupport_iff_eventuallyEq.mpr (heZ n h)) hx)
  have hvF (n : ℕ) (x : ℝ) (hx : 0<x) :
      deriv (F n) x = deriv mask (N n * u x) * v x := by
    have hd := (((mask_smooth.differentiable one_ne_zero _).hasDerivAt.comp x
      ((dU x).const_mul (N n))).div_const (N n)).congr_of_eventuallyEq (heP n hx)
    rw [hd.deriv, ueq x hx.le]
    field_simp [(hN n).ne']
  have h1 (n : ℕ) : MemLp (F n) 2 μ :=
    (hF n).continuous.memLp_of_hasCompactSupport (hcompact n)
  have h2 (n : ℕ) : MemLp (deriv (F n)) 2 μ :=
    ((hF n).continuous_deriv le_rfl).memLp_of_hasCompactSupport (hcompact n).deriv
  have htop : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim (x : ℝ) (hx : 0<x) : ∀ᶠ n in atTop, 2 < N n * u x :=
    (htop.atTop_mul_const (s.positive x hx)).eventually_gt_atTop 2
  have A := l2_convergence hu h1 (C:=1) zero_le_one (fun n x hx => by
    rw [(heP n hx).eq_of_nhds]
    simp only [G, ueq x hx.le, mask, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (hN n), abs_of_nonneg (smoothTransition.nonneg _), one_mul]
    have h := smoothTransition.le_one (N n * u x - 1)
    apply (div_le_iff₀ (hN n)).mpr
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg (hN n).le (abs_nonneg (u x)))])
    (fun x hx => (lim x hx).mono fun n hn => by
      rw [(heP n hx).eq_of_nhds]
      simp [G, ueq x hx.le,mask_id hn.le, (hN n).ne'])
  obtain ⟨C,hC,hC'⟩ := mask_deriv_bound
  have D := l2_convergence hv h2 (C:=C) (zero_le_one.trans hC) (fun n x hx => by
    rw [hvF n x hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC' _) (norm_nonneg _))
    (fun x hx => (lim x hx).mono fun n hn => by rw [hvF n x hx,mask_deriv_id hn,one_mul])
  apply mem_closure_of_tendsto (A.prodMk_nhds D)
  exact Eventually.of_forall fun n => ⟨F n,hF n,hcompact n,hi n,(h1 n).coeFn_toLp,(h2 n).coeFn_toLp⟩

/-- Full variational statement for the same selected branch and normalized
spatial function used to prepare the evolution. -/
theorem physical_form_minimizer (B : ProfileModel.Barrier) {vc : ℝ} {k : ℝ → ℝ}
    (g : B.CappedGround vc k) :
    ∀ᶠ q in atTop,
      let N := (sqrt (B.capMass (fun r => (k r)^2) (fun r => rootH vc r (k r)) q))⁻¹
      let u := fun x => N * BarrierWave.wave B vc q (k q) x
      let v := fun x => N * BarrierWave.velocity B vc q (k q) x
      let V := BarrierWave.potential B vc q
      ∃ z ∈ dirichletFormDomain, (z.1 : ℝ → ℝ) =ᵐ[μ] u ∧ (z.2 : ℝ → ℝ) =ᵐ[μ] v ∧
        (∫ x, (u x)^2 ∂μ) = 1 ∧ (∫ x, (v x)^2 + V x * (u x)^2 ∂μ) = (k q)^2 ∧
        ∀ w ∈ dirichletFormDomain, (k q)^2 * (∫ x, (w.1 x)^2 ∂μ) ≤
          (∫ x, (w.2 x)^2 ∂μ) + ∫ x, V x * (w.1 x)^2 ∂μ := by
  filter_upwards [g.mode] with q hq
  obtain ⟨hk,hh,hE,hp,hR,_⟩ := hq
  let b := B.a+B.d
  let m := rootH vc q (k q)
  let N := (sqrt (B.capMass (fun r => (k r)^2) (fun r => rootH vc r (k r)) q))⁻¹
  let u := fun x => N * BarrierWave.wave B vc q (k q) x
  let v := fun x => N * BarrierWave.velocity B vc q (k q) x
  let V := BarrierWave.potential B vc q
  have hb : ∀ x ∈ Icc 0 B.d, 0 < capValue B.finite B.a q (k q) x := by
    intro x hx
    have hy := hp (B.a+x) ⟨add_pos_of_pos_of_nonneg B.well_pos hx.1, add_le_add_right hx.2 _⟩
    simpa only [ProfileModel.Barrier.regular,(regular_barrier_data B.finite hk.ne' B.a q hx.1).1,
      Complex.ofReal_re] using hy
  have hw : ∀ x ∈ Ioc 0 B.a, 0 < sin (k q*x)/(k q) := by
    intro x hx
    have H := hp x ⟨hx.1,hx.2.trans (le_add_of_nonneg_right B.width_pos.le)⟩
    rcases hx.2.lt_or_eq with h|rfl
    · simpa only [ProfileModel.Barrier.regular,(ProfileWall.regular_well B.finite h q _).1,
        (real_well hk.ne' x).1, Complex.ofReal_re] using H
    · have e0 := (ProfileWall.regular_exit B.finite B.a (le_refl (0:ℝ)) q ((k q)^2:ℝ)).1
      simp only [add_zero,(ProfileTransfer.neumann_initial B.finite q _).1,
        (ProfileBasis.dirichlet_initial B.finite q _).1, one_mul, zero_mul] at e0
      simpa only [ProfileModel.Barrier.regular,e0, add_zero, (real_well hk.ne' _).1,
        Complex.ofReal_re] using H
  have hr : capSlope B.finite B.a q (k q) B.d + m*capValue B.finite B.a q (k q) B.d=0 := by
    obtain ⟨hy,hv'⟩ := regular_barrier_data B.finite hk.ne' B.a q B.width_pos.le
    change (ProfileWall.regular B.finite B.a q).v ((k q)^2:ℝ) b +
      (m:ℂ)*(ProfileWall.regular B.finite B.a q).y ((k q)^2:ℝ) b=0 at hR
    dsimp only [b] at hR
    rwa [hy,hv',← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_eq_zero] at hR
  have state : CapState V ((k q)^2) u v :=
    (BarrierWave.physical_state B hk.ne' hh hE hw hb hr).2.2
  have dec : Tendsto u atTop (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ => x-b) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-b) tendsto_id
    have he := tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg (neg_neg_of_pos hh))
    have H := (he.const_mul (BarrierWave.interior B q (k q) b)).const_mul N
    simp only [mul_zero] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop b] with x h
    simp [u,BarrierWave.wave,continueAt,BarrierWave.outside,b,
      show B.a+B.d≤x from h]
  have hV : ProfileTransfer.FiniteProfile V := .glue b
    (patch_profile (.smooth continuous_const) ((shifted_profile B.finite B.a).scale (q^2)) B.a) continuous_const
  have ext (x : ℝ) (hx : b<x) : V x=q^2*vc ∧ v x = -m*u x := by
    simp only [V,BarrierWave.potential,v,u,BarrierWave.velocity,BarrierWave.wave,
      continueAt, show B.a+B.d≤x from hx.le, ite_true,m]
    exact ⟨trivial,by ring⟩
  obtain ⟨vi,_,val⟩ := state.expectation hV (add_pos B.well_pos B.width_pos).le ext dec
  have hL := (memLp_two_iff_integrable_sq state.cu.aestronglyMeasurable).mpr state.squareIntegrable
  have hD := (memLp_two_iff_integrable_sq state.cv.aestronglyMeasurable).mpr vi
  exact ⟨(hL.toLp u,hD.toLp v), positive_mode_mem_dirichletFormDomain state dec hL hD,
    hL.coeFn_toLp, hD.coeFn_toLp, state.normalized,val,
    fun _ hw' => cap_rayleigh_form_domain state (cap_potential_bounded B vc q) hw'⟩

end ABCFormal.PaperCriteriaForm
