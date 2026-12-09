import ABCFormal.PoschlModeNorm
import ABCFormal.PoschlPoleLimit

/-! A positive first limiting cavity mode prevents cancellation in the
complex projection of an entire, normalized capped eigenstate. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries
open ABCFormal.PoschlTeller

def fullPoleCoupling (q c : ℝ) (p : ℂ) (ψ : ℝ → ℝ) : ℂ :=
  ∫ x in Ioi (0:ℝ), pairRegular (q^2) (log (c*q)) p x*(ψ x:ℂ)

theorem positive_mode_lower_line {A u v : ℝ → ℝ} (h : ABCFormal.DirichletZeroSolution A u v)
    (hpos : ∀ x, 0 < x → 0 < u x) {R : ℝ} (hR : 0 < R) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Icc 0 R, a*x ≤ u x := by
  have hn : {x | (1:ℝ)/2 < v x} ∈ 𝓝[≥] (0:ℝ) :=
    (h.v_cont 0 (mem_Ici.mpr le_rfl)).eventually (lt_mem_nhds (by rw [h.v_zero];norm_num))
  obtain ⟨d,hd,hsmall⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset hR).mp hn
  have hd0 := hd.1
  obtain ⟨b,hb,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by linarith [hd.2] : d/2 ≤ R))
    (h.u_cont.mono (fun x hx => (show 0 ≤ d/2 by linarith).trans hx.1))
  let a := min (1/2) (u b / R)
  have hbp : 0 < u b := hpos b (by linarith [hb.1])
  refine ⟨a,lt_min (by norm_num) (div_pos hbp hR),?_⟩
  intro x hx
  by_cases hxs : x ≤ d/2
  · have H := image_le_of_deriv_right_le_deriv_boundary (f:=fun t : ℝ => 1/2*t) (f':=fun _=>1/2)
      (a:=0) (b:=x) (by fun_prop) (fun t _ => by simpa only [id_eq, mul_one] using
        ((hasDerivAt_id t).const_mul ((1:ℝ)/2)).hasDerivWithinAt) (by simp [h.u_zero])
      (h.u_cont.mono Icc_subset_Ici_self) (fun t ht => h.u_right t ht.1)
      (fun t ht => le_of_lt (hsmall ⟨ht.1,by linarith [ht.2]⟩)) (right_mem_Icc.mpr hx.1)
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) hx.1).trans H
  · have hb' := hmin ⟨(le_of_not_ge hxs),hx.2⟩
    calc
      a*x ≤ (u b/R)*x := mul_le_mul_of_nonneg_right (min_le_right ..) hx.1
      _ ≤ (u b/R)*R := mul_le_mul_of_nonneg_left hx.2 (div_nonneg hbp.le hR.le)
      _ = u b := div_mul_cancel₀ _ hR.ne'
      _ ≤ u x := hb'

/-- No lower bound on a pole residue or its source coupling is an input.
The hypotheses here are compact convergence to a strictly positive
limiting solution, and uniform L¹ tightness of the absolute projection. -/
theorem full_coupling_bounds {c E p₀ : ℝ} {eig : ℝ → ℝ} {p : ℝ → ℂ}
    {ψ dψ : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hc : 0 < c) (hE : 0 ≤ E) (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hp : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hu : ABCFormal.DirichletZeroSolution (fun x => liouvillePotential c x - p₀^2) u v)
    (hground : ∀ x, 0 < x → 0 < u x)
    (hprep : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q))
    (htight : ∀ ε : ℝ, 0 < ε → ∀ L₀ : ℝ, ∃ L ≥ L₀, ∀ᶠ q : ℝ in atTop,
      IntegrableOn (fun x => pairRegular (q^2) (log (c*q)) (p q) x*(ψ q x:ℂ)) (Ioi L) ∧
      (∫ x in Ioi L, ‖pairRegular (q^2) (log (c*q)) (p q) x*(ψ q x:ℂ)‖) ≤ ε) :
    ∃ m M : ℝ, 0 < m ∧ ∀ᶠ q : ℝ in atTop, m ≤ ‖fullPoleCoupling q c (p q) (ψ q)‖ ∧
      ‖fullPoleCoupling q c (p q) (ψ q)‖ ≤ M := by
  let R := preparationRadius c E
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨a,ha,haU⟩ := positive_mode_lower_line hu hground hR
  let m := a*(1/(8*(1+E)^2))
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨L,hL,ht⟩ := htight (m/4) (by positivity) R
  have hL0 := hR.trans_le hL
  set K := (1+E)*L
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := m/(4*K)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨U,hU⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 L) (hu.u_cont.mono Icc_subset_Ici_self)
  have hU0 := (norm_nonneg _).trans (hU 0 ⟨le_rfl,hL0.le⟩)
  have hB : Tendsto (fun q : ℝ => log (c*q)) atTop atTop := tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hcav := (Metric.tendstoUniformlyOn_iff.mp (cavityData_liouville_limit hc hp₀ hp₁ hp hu hL0.le)) δ hδ
  have hpn : ‖(p₀:ℂ)‖ < 1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀]
  refine ⟨m/2,U*K+m,by positivity,?_⟩
  filter_upwards [hprep,ht,hcav,hB.eventually_ge_atTop R,eventually_gt_atTop (0:ℝ),
    hp.norm.eventually (gt_mem_nhds hpn),hp.eventually_ne (Complex.ofReal_ne_zero.mpr hp₀.ne')] with q hq htq hlim hBq hq0 hpq hn
  let s := pairRegular (q^2) (log (c*q)) (p q)
  let f := fun x => s x*(ψ q x:ℂ)
  let g := fun x => u x*ψ q x
  have hC := (continuous_iff_continuousAt.mpr (fun x => ((pairRegular_spatial_IVP (sq_nonneg q) hpq.le hn (log (c*q))).choose_spec.2.2 x).1.continuousAt))
  have hfc : Continuous f := hC.mul (Complex.continuous_ofReal.comp hq.cont)
  have hgc : ContinuousOn g (Ici 0) := hu.u_cont.mul hq.cont.continuousOn
  have hgi {b : ℝ} (hb : 0 ≤ b) := (hgc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ:=volume) hb
  have hgu (x : ℝ) (hx : 0 ≤ x) : 0 ≤ u x := by rcases hx.eq_or_lt with h|h; rw [← h,hu.u_zero]; exact (hground x h).le
  have hGP (x : ℝ) (hx : 0 ≤ x) := mul_nonneg (hgu x hx) (hq.nonneg x hx)
  have hmass := capped_compact_overlap hc hE hq0 hBq hq.toPreparedEnergy
  have hgl : m ≤ ∫ x in (0:ℝ)..L,g x := by
    apply le_trans _ (intervalIntegral.integral_mono_interval (μ:=volume) (a:=(0:ℝ)) (b:=R)
      le_rfl hR.le hL ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono fun x hx => hGP x hx.1.le) (hgi hL0.le))
    apply (mul_le_mul_of_nonneg_left hmass.1 ha.le).trans
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hR.le
      ((continuous_const.mul (continuous_id.mul hq.cont)).intervalIntegrable _ _) (hgi hR.le)
    intro x hx
    exact (mul_assoc a x (ψ q x)).symm.le.trans (mul_le_mul_of_nonneg_right (haU x hx) (hq.nonneg x hx.1))
  have hsource : (∫ x in (0:ℝ)..L,ψ q x) ≤ K := by
    have hb := intervalIntegral.integral_mono_on (μ:=volume) hL0.le (hq.cont.intervalIntegrable _ _)
      (intervalIntegrable_const (c:=1+E)) (fun x hx => by
        have hh := hq.toPreparedEnergy.point_bound hx.1
        nlinarith [sq_nonneg (ψ q x-1),sq_nonneg E])
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,K,mul_comm] using hb
  have hgh : (∫ x in (0:ℝ)..L,g x) ≤ U*K := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hsource hU0)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hL0.le (hgi hL0.le) ((continuous_const.mul hq.cont).intervalIntegrable _ _)
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (hq.nonneg x hx.1)
    exact (le_abs_self _).trans (hU x hx)
  have err (x : ℝ) (hx : x ∈ Icc 0 L) : ‖f x-(g x:ℂ)‖ ≤ δ*ψ q x := by
    have hh := hlim x hx
    change dist ((u x:ℂ),(v x:ℂ)) (cavityData q c (p q) x) < δ at hh
    have hh1 : ‖s x-(u x:ℂ)‖ ≤ δ := by
      have h1 := (le_max_left _ _).trans hh.le
      change dist (u x:ℂ) (s x) ≤ δ at h1
      simpa only [dist_eq_norm,norm_sub_rev] using h1
    change ‖s x*(ψ q x:ℂ)-((u x*ψ q x:ℝ):ℂ)‖ ≤ _
    rw [Complex.ofReal_mul,←sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hq.nonneg x hx.1)]
    exact mul_le_mul_of_nonneg_right hh1 (hq.nonneg x hx.1)
  have hdiff : ‖(∫ x in (0:ℝ)..L,f x)-((∫ x in (0:ℝ)..L,g x : ℝ):ℂ)‖ ≤ m/4 := by
    rw [← intervalIntegral.integral_ofReal]
    have hi2 : IntervalIntegrable (fun x => (g x:ℂ)) volume 0 L :=
      (Complex.continuous_ofReal.comp_continuousOn (hgc.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hL0.le
    rw [← intervalIntegral.integral_sub (μ:=volume) (f:=f) (g:=fun x => (g x:ℂ)) (hfc.intervalIntegrable _ _) hi2]
    apply (intervalIntegral.norm_integral_le_integral_norm hL0.le).trans
    have hh := intervalIntegral.integral_mono_on (μ:=volume) hL0.le
      (((hfc.continuousOn.sub (Complex.continuous_ofReal.comp_continuousOn (hgc.mono Icc_subset_Ici_self))).norm).intervalIntegrable_of_Icc hL0.le)
      ((continuous_const.mul hq.cont).intervalIntegrable _ _) err
    change (∫ x in (0:ℝ)..L, ‖f x - (g x:ℂ)‖) ≤ ∫ x in (0:ℝ)..L, δ * ψ q x at hh
    rw [intervalIntegral.integral_const_mul] at hh
    apply hh.trans ((mul_le_mul_of_nonneg_left hsource hδ.le).trans_eq ?_)
    dsimp [δ]; field_simp
  have htail := (norm_integral_le_integral_norm (μ:=volume.restrict (Ioi L)) f).trans htq.2
  have hsplit : fullPoleCoupling q c (p q) (ψ q) = (∫ x in (0:ℝ)..L,f x) + ∫ x in Ioi L,f x := by
    change (∫ x in Ioi (0:ℝ),f x) = _
    rw [← Ioc_union_Ioi_eq_Ioi hL0.le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hfc.intervalIntegrable 0 L).1 htq.1,intervalIntegral.integral_of_le hL0.le]
  have htotal : ‖fullPoleCoupling q c (p q) (ψ q) - ((∫ x in (0:ℝ)..L,g x : ℝ):ℂ)‖ ≤ m/2 := by
    rw [hsplit,add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith)
  have hmod := abs_norm_sub_norm_le (fullPoleCoupling q c (p q) (ψ q)) ((∫ x in (0:ℝ)..L,g x : ℝ):ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hm.le.trans hgl)] at hmod
  have habs := abs_le.mp (hmod.trans htotal)
  exact ⟨by linarith only [habs.1,hgl],by linarith only [habs.2,hgh,hm]⟩

end ABCFormal.PoschlSeries
