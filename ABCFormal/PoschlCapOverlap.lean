import ABCFormal.PoschlCapExterior
import ABCFormal.PoschlCapBranch
import ABCFormal.PoschlInner

/-! Full positive capped-state overlap, including the infinite exterior. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries
open ABCFormal.PoschlTeller

def capOverlap (q B : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0:ℝ), (regularValue (q^2) B 0 x).re*ψ x

/-- Positive normalized eigenfunction data, with a fixed upper bound on the
energy, for the actual preparation potential frozen at the crest. -/
structure CappedPreparation (q B eig E : ℝ) (ψ dψ : ℝ → ℝ) : Prop
    extends PreparedEnergy ψ dψ (cappedPotential q B) E where
  eigen_pos : 0 < eig
  eigen_le : eig ≤ E
  equation : ∀ x, 0 ≤ x → HasDerivAt dψ ((cappedPotential q B x - eig)*ψ x) x

def capOverlapMajor (c E : ℝ) : ℝ :=
  let R := preparationRadius c E
  (1+2*exp 4*E) * (exp ((1+(2*exp R/c)^2)*R) * (R*(1+E)))

theorem cap_overlap_bounds_of_branch {q c eig E : ℝ} {ψ dψ : ℝ → ℝ}
    (hc : 0 < c) (hq : 4 ≤ q) (hB : preparationRadius c E ≤ log (c*q))
    (h : CappedPreparation q (log (c*q)) eig E ψ dψ)
    {m : ℝ} (hm : q-1 ≤ m) (hder : dψ (log (c*q)) = -m*ψ (log (c*q)))
    (hcap : ∀ x, log (c*q) ≤ x → ψ x = ψ (log (c*q))*exp (-m*(x-log (c*q)))) :
    IntegrableOn (fun x => (regularValue (q^2) (log (c*q)) 0 x).re*ψ x) (Ioi 0) ∧
      1/(8*(1+E)^2) ≤ capOverlap q (log (c*q)) ψ ∧
      capOverlap q (log (c*q)) ψ ≤ capOverlapMajor c E * exp (E*(log (c*q))^2) := by
  let R := preparationRadius c E
  let B := log (c*q)
  let u := fun x => (regularValue (q^2) B 0 x).re
  let F := fun x => u x*ψ x
  have hq0 : 0 < q := by linarith
  have hE := h.eigen_pos.le.trans h.eigen_le
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left ..)
  have hb : 0 ≤ B := hR.trans hB
  obtain ⟨v,hs⟩ := regularValue_zero_real_IVP (sq_pos_of_pos hq0) B
  have hV (x : ℝ) (_ : 0 ≤ x) : 0 ≤ q^2 / cosh (x-B)^2 := by positivity
  have hpot (x : ℝ) (hx : x ≤ B) : cappedPotential q B x = q^2/cosh (x-B)^2 := by
    simp [cappedPotential,potential,min_eq_left hx,div_pow]
  have heq (x : ℝ) (hx : x ∈ Icc 0 B) : HasDerivAt dψ ((q^2/cosh (x-B)^2 - eig)*ψ x) x := by
    simpa only [← hpot x hx.2] using h.equation x hx.1
  have hforb (x : ℝ) (hx : x ∈ Icc R B) : eig ≤ q^2/cosh (x-B)^2 := by
    rw [← hpot x hx.2]
    apply le_trans _ (capped_tail_floor hc hq0 hB hx.1)
    have h1 : 2*c*(1+E) ≤ exp R := by
      simpa only [R, preparationRadius, Real.exp_log (show 0<2*c*(1+E) by positivity)] using
        Real.exp_le_exp.mpr (le_max_right 1 (log (2*c*(1+E))))
    have h2 : 2*(1+E) ≤ exp R/c := (le_div_iff₀ hc).mpr (by linarith)
    nlinarith [h.eigen_le,pow_le_pow_left₀ (by positivity : 0≤2*(1+E)) h2 2,sq_nonneg E]
  have hBC : dψ B ≤ 0 := by rw [hder]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (h.nonneg B hb)
  obtain ⟨hI,hW⟩ := cap_interior_overlap hs hV h.eigen_pos hR hB h.wall h.nonneg h.deriv heq hforb hBC
  have hM := capped_compact_overlap hc hE hq0 hB h.toPreparedEnergy
  have hlocal := innerOverlap_bounds hc hq0 hR h.cont.continuousOn (fun x hx => h.nonneg x hx.1)
  change (_ ≤ innerOverlap (q^2) B R ψ) ∧ _ at hlocal
  obtain ⟨hT,hTout⟩ := cap_exterior_overlap hs hq hm hb (h.nonneg B hb) h.cont hcap
  have hW' : (v B+m*u B)*ψ B = eig*(∫ x in (0:ℝ)..B,F x) := by
    rw [hder] at hW
    change _ = eig*(∫ x in (0:ℝ)..B,u x*ψ x)
    convert hW using 1
    ring
  change (∫ x in Ioi B, F x) ≤ 2*exp 4*((v B+m*u B)*ψ B) at hTout
  rw [hW'] at hTout
  have hfc : ContinuousOn F (Ici 0) := hs.u_cont.mul h.cont.continuousOn
  have hi := (hfc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ:=volume) hb
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x :=
    mul_nonneg (hx.trans (hs.lower_bounds hV x hx).1) (h.nonneg x hx)
  have htot : capOverlap q B ψ = (∫ x in (0:ℝ)..B,F x) + ∫ x in Ioi B,F x := by
    change (∫ x in Ioi (0:ℝ), F x) = _
    rw [← Ioc_union_Ioi_eq_Ioi hb,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi.1 hT,
      intervalIntegral.integral_of_le hb]
  refine ⟨?_,?_,?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi hb,integrableOn_union]
    exact ⟨hi.1,hT⟩
  · have hsub := intervalIntegral.integral_mono_interval (μ:=volume) (a:=(0:ℝ)) (b:=R)
      le_rfl hR hB ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono fun x hx => hpos x hx.1.le) hi
    have htail : 0 ≤ ∫ x in Ioi B,F x := integral_nonneg_of_ae
      ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun x hx => hpos x (hb.trans hx.le))
    rw [htot]
    exact (hM.1.trans hlocal.1).trans (hsub.trans (le_add_of_nonneg_right htail))
  · have hIB0 : 0 ≤ ∫ x in (0:ℝ)..B,F x :=
      intervalIntegral.integral_nonneg hb (fun x hx => hpos x hx.1)
    have hle : capOverlap q B ψ ≤ (1+2*exp 4*E)*(∫ x in (0:ℝ)..B,F x) := by
      rw [htot]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h.eigen_le) hIB0) (exp_pos 4).le]
    apply hle.trans
    change _ ≤ ((1+2*exp 4*E)*(exp ((1+(2*exp R/c)^2)*R)*(R*(1+E))))*exp (E*B^2)
    rw [mul_assoc (1+2*exp 4*E)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hI.trans
    apply mul_le_mul _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.eigen_le (sq_nonneg B)))
      (exp_pos _).le (by positivity)
    exact hlocal.2.trans (mul_le_mul_of_nonneg_left hM.2 (exp_pos _).le)

/-- No separate assumption on the tail of the prepared eigenfunction enters
these bounds: the normalizable exterior branch follows from the ODE. -/
theorem capped_overlap_bounds {q c eig E : ℝ} {ψ dψ : ℝ → ℝ}
    (hc : 0 < c) (hq : max 4 (E+4) ≤ q) (hB : preparationRadius c E ≤ log (c*q))
    (h : CappedPreparation q (log (c*q)) eig E ψ dψ) :
    IntegrableOn (fun x => (regularValue (q^2) (log (c*q)) 0 x).re*ψ x) (Ioi 0) ∧
      1/(8*(1+E)^2) ≤ capOverlap q (log (c*q)) ψ ∧
      capOverlap q (log (c*q)) ψ ≤ capOverlapMajor c E * exp (E*(log (c*q))^2) := by
  have h4 := (le_max_left _ _).trans hq
  have hE := (le_max_right _ _).trans hq
  have hb := (show 0≤preparationRadius c E from zero_le_one.trans (le_max_left ..)).trans hB
  let m := sqrt (q^2-eig)
  have hs : 0 < q^2-eig := by nlinarith [h.eigen_le, sq_nonneg (q-2)]
  have hm : 0 < m := sqrt_pos.mpr hs
  have hm2 : m^2 = q^2-eig := sq_sqrt hs.le
  have hm' : q-1 ≤ m := by
    by_contra! hlt
    have := mul_self_lt_mul_self hm.le hlt
    nlinarith [h.eigen_le]
  obtain ⟨hd,ht⟩ := capped_decaying_branch h.toPreparedEnergy hb hm (fun x hx => by
    have hx0 := hb.trans hx
    have hx' := h.equation x hx0
    simpa [cappedPotential,potential,min_eq_right hx,hm2] using hx')
  exact cap_overlap_bounds_of_branch hc h4 hB h hm' hd
    (fun x hx => by simpa only [neg_mul] using ht x hx)

theorem capped_overlap_log_cost {c E : ℝ} {eig : ℝ → ℝ} {ψ dψ : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hE : 0 ≤ E)
    (h : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q)) :
    Tendsto (fun q : ℝ => log (capOverlap q (log (c*q)) (ψ q))/(π*q)) atTop (𝓝 0) := by
  have hB : Tendsto (fun q : ℝ => log (c*q)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hqπ : Tendsto (fun q : ℝ => π*q) atTop atTop := tendsto_id.const_mul_atTop pi_pos
  have hc0 (K : ℝ) : Tendsto (fun q : ℝ => K/q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlog1 : Tendsto (fun q : ℝ => log q/q) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlog2 : Tendsto (fun q : ℝ => (log q)^2/q) atTop (𝓝 0) := Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero
  have hsq : Tendsto (fun q : ℝ => (log (c*q))^2/q) atTop (𝓝 0) := by
    have ht := ((hc0 ((log c)^2)).add (hlog1.const_mul (2*log c))).add hlog2
    rw [mul_zero,add_zero,zero_add] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    rw [Real.log_mul hc.ne' hq.ne']; ring
  have hM : 0 < capOverlapMajor c E := by
    have hR : 0 < preparationRadius c E := zero_lt_one.trans_le (le_max_left ..)
    dsimp only [capOverlapMajor]
    positivity
  have hm : 0 < 1/(8*(1+E)^2) := by positivity
  have hl := (tendsto_const_nhds (x:=log (1/(8*(1+E)^2)))).div_atTop hqπ
  have hu := ((tendsto_const_nhds (x:=log (capOverlapMajor c E))).div_atTop hqπ).add (hsq.const_mul (E/π))
  simp only [mul_zero,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [h,eventually_ge_atTop (max 4 (E+4)),hB.eventually_ge_atTop (preparationRadius c E),
      eventually_gt_atTop (0:ℝ)] with q hq hq' hb hq0
    exact div_le_div_of_nonneg_right (Real.log_le_log hm (capped_overlap_bounds hc hq' hb hq).2.1) (mul_pos pi_pos hq0).le
  · filter_upwards [h,eventually_ge_atTop (max 4 (E+4)),hB.eventually_ge_atTop (preparationRadius c E),
      eventually_gt_atTop (0:ℝ)] with q hq hq' hb hq0
    obtain ⟨_,hlo,hhi⟩ := capped_overlap_bounds hc hq' hb hq
    have hb := Real.log_le_log (hm.trans_le hlo) hhi
    rw [Real.log_mul hM.ne' (exp_ne_zero _), log_exp] at hb
    apply (div_le_div_of_nonneg_right hb (mul_pos pi_pos hq0).le).trans_eq
    ring

end ABCFormal.PoschlSeries
