import ABCFormal.CapTightModel
noncomputable section
set_option maxHeartbeats 600000
namespace ABCFormal.PoschlSeries
open Set Real Filter MeasureTheory ABCFormal.PoschlTeller
open scoped Topology Interval

private theorem glue_major {f : ℝ→ℂ} {L B K ε : ℝ} (hLB : L≤B) (hK : 0≤K)
    (hc : Continuous f) (hi : IntegrableOn f (Ioi B))
    (hs : (∫ x in Ioi B, ‖f x‖)<ε/2)
    (hsmall : 2*K*exp ((-(1:ℝ)/2)*L)<ε/2)
    (hf : ∀ x∈Ioc L B, ‖f x‖≤K*exp ((-(1:ℝ)/2)*x)) :
    IntegrableOn f (Ioi L) ∧ (∫ x in Ioi L, ‖f x‖)≤ε := by
  let G := fun x : ℝ => K*exp ((-(1:ℝ)/2)*x)
  have hiG : IntegrableOn G (Ioi L) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1:ℝ)/2<0) L).const_mul K
  have hi₁ : IntegrableOn f (Ioc L B) := (hc.intervalIntegrable (μ:=volume) L B).1
  have hsub : Ioc L B ⊆ Ioi L := fun _ hx => hx.1
  have hloc : (∫ x in Ioc L B, ‖f x‖)≤∫ x in Ioc L B, G x :=
    integral_mono_ae hi₁.norm (hiG.mono_set hsub)
      ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun x hx => hf x hx))
  have hmono : (∫ x in Ioc L B, G x)≤∫ x in Ioi L, G x :=
    setIntegral_mono_set hiG (Eventually.of_forall fun x => mul_nonneg hK (exp_pos _).le)
      (Eventually.of_forall fun _ hx => hsub hx)
  have hGl : (∫ x in Ioi L, G x)=2*K*exp ((-(1:ℝ)/2)*L) := by
    dsimp [G]; rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : -(1:ℝ)/2<0)]; ring
  rw [← Ioc_union_Ioi_eq_Ioi hLB,integrableOn_union,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₁.norm hi.norm]
  exact ⟨⟨hi₁,hi⟩,by linarith only [hs,hloc,hmono,hGl,hsmall]⟩

/-- Uniform tightness of the entire complex pole / capped-state source integral. -/
theorem capped_full_pole_tight {c E : ℝ} (hc : 0<c) (hE : 0≤E)
    (ε : ℝ) (hε : 0<ε) (R : ℝ) :
    ∃ L : ℝ, R≤L ∧ 0≤L ∧ ∀ᶠ q : ℝ in atTop, ∀ (eig : ℝ) (ψ dψ : ℝ→ℝ) (p : ℂ),
      CappedPreparation q (log (c*q)) eig E ψ dψ → ‖p‖≤1/2 → p≠0 →
      IntegrableOn (fun x => pairRegular (q^2) (log (c*q)) p x*(ψ x:ℂ)) (Ioi L) ∧
      (∫ x in Ioi L, ‖pairRegular (q^2) (log (c*q)) p x*(ψ x:ℂ)‖) ≤ ε := by
  obtain ⟨L₀,K,hL₀,hK,hcontrol⟩ := cap_tight_bounds hc E hE
  have hdec : Tendsto (fun x : ℝ => exp ((-(1:ℝ)/2)*x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
  have hsmall : ∀ᶠ x : ℝ in atTop, 2*K*exp ((-(1:ℝ)/2)*x)<ε/2 := by
    apply Filter.Tendsto.eventually_lt_const (by linarith : 0<ε/2)
    simpa using hdec.const_mul (2*K)
  obtain ⟨L,hRL,hL₀L,hsmallL⟩ := ((eventually_ge_atTop R).and ((eventually_ge_atTop L₀).and hsmall)).exists
  have hL : 0≤L := by linarith
  refine ⟨L,hRL,hL,?_⟩
  have hBtop : Tendsto (fun q : ℝ => log (c*q)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  have ht : ∀ᶠ q : ℝ in atTop, (8*exp 4*c*K)*exp ((-(1:ℝ)/2)*log (c*q))<ε/2 := by
    apply Filter.Tendsto.eventually_lt_const (by linarith : 0<ε/2)
    simpa [Function.comp_def] using (hdec.comp hBtop).const_mul (8*exp 4*c*K)
  filter_upwards [hcontrol,eventually_ge_atTop (max 4 (E+4)),hBtop.eventually_ge_atTop L,ht] with q hctrl hq hLB htail
  intro eig ψ dψ p h hp hp0
  let B := log (c*q)
  let u := fun x => (regularValue (q^2) B 0 x).re
  let m := sqrt (q^2-eig)
  let f := fun x => pairRegular (q^2) B p x*(ψ x:ℂ)
  have h4 := (le_max_left _ _).trans hq
  have hqE := (le_max_right _ _).trans hq
  have hqp : 0<q := by linarith
  have hB : 0≤B := hL.trans hLB
  have hm2 : m^2=q^2-eig := sq_sqrt (by nlinarith [h.eigen_le,sq_nonneg (q-2)])
  have hm0 : 0<m := sqrt_pos.mpr (by nlinarith [h.eigen_le,sq_nonneg (q-2)])
  have hm : q-1≤m := by
    by_contra! hh
    have ht' := mul_self_lt_mul_self hm0.le hh
    nlinarith [h.eigen_le]
  obtain ⟨hdcap,hψtail⟩ := capped_decaying_branch h.toPreparedEnergy hB hm0 (fun x hx => by
    have heq := h.equation x (hB.trans hx)
    change HasDerivAt dψ ((cappedPotential q B x-eig)*ψ x) x at heq
    simpa [cappedPotential,potential,min_eq_right hx,hm2] using heq)
  obtain ⟨v,hs⟩ := regularValue_zero_real_IVP (sq_pos_of_pos hqp) B
  have heq (x : ℝ) (hx : x∈Icc 0 B) : HasDerivAt dψ ((q^2/cosh (x-B)^2-eig)*ψ x) x := by
    have H := h.equation x hx.1
    change HasDerivAt dψ ((cappedPotential q B x-eig)*ψ x) x at H
    simpa [cappedPotential,potential,min_eq_left hx.2,div_pow] using H
  have hBC : dψ B≤0 := by rw [hdcap]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm0.le) (h.nonneg _ hB)
  have hW := (cap_interior_overlap hs (fun x _ => by positivity) h.eigen_pos hB (le_refl B)
    h.wall h.nonneg h.deriv heq (fun x hx => by
      obtain rfl := le_antisymm hx.2 hx.1
      simp; nlinarith [h.eigen_le,sq_nonneg (q-2)]) hBC).2
  rw [hdcap] at hW
  obtain ⟨hflank,hboundary⟩ := hctrl eig ψ dψ h
  have hbd : (v B+m*u B)*ψ B≤K := by
    change v B*ψ B-u B*(-m*ψ B)=_ at hW
    nlinarith only [hW,hboundary]
  obtain ⟨hi₂,hh₂⟩ := capped_pole_exterior h4 hm hB h.cont h.nonneg (by simpa only [neg_mul] using hψtail) hp hp0 hs
  have hcf : Continuous f := by
    obtain ⟨_,_,_,hd⟩ := pairRegular_spatial_IVP (sq_nonneg q) hp hp0 B
    exact (continuous_iff_continuousAt.mpr (fun x => (hd x).1.continuousAt)).mul (Complex.continuous_ofReal.comp h.cont)
  have he : exp (B/2)/q=c*exp ((-(1:ℝ)/2)*B) := by
    rw [div_eq_iff hqp.ne',mul_right_comm]
    have hlog : exp B=c*q := exp_log (mul_pos hc hqp)
    rw [← hlog,← exp_add]
    congr 1; ring
  have hremote : (∫ x in Ioi B, ‖f x‖) < ε/2 := by
    apply hh₂.trans_lt
    apply (mul_le_mul_of_nonneg_left hbd (by positivity : 0≤8*exp 4*exp (B/2)/q)).trans_lt
    calc
      (8*exp 4*exp (B/2)/q)*K = (8*exp 4)*(exp (B/2)/q)*K := by ring
      _ = (8*exp 4*c*K)*exp ((-(1:ℝ)/2)*B) := by rw [he]; ring
      _ < ε/2 := htail
  apply glue_major hLB hK.le hcf hi₂ hremote hsmallL
  intro x hx
  have hx0 := hL.trans hx.1.le
  have ha := mul_le_mul_of_nonneg_right (pairRegular_modulus_le hqp hp hp0 hp B hx0) (h.nonneg x hx0)
  have hb := mul_le_mul_of_nonneg_left (hflank x ⟨hL₀L.trans hx.1.le,hx.2⟩) (exp_pos ((1/2)*x)).le
  change ‖pairRegular (q^2) B p x*(ψ x:ℂ)‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg x hx0)]
  apply ha.trans
  rw [mul_assoc]
  apply hb.trans_eq
  rw [mul_left_comm,← exp_add]
  congr 2; ring
end ABCFormal.PoschlSeries
