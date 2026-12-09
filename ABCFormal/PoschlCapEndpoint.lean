import ABCFormal.PoschlPrepared
import ABCFormal.PoschlCapCut
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The entire exterior exponential tail of a capped preparation is retained
in the actual real-energy threshold Fourier integral. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Metric Complex MeasureTheory
open scoped Topology Interval NNReal
open ABCFormal.PoschlTeller

private theorem profile_geometric {g M : ℝ} (hg : 0≤g) (hM : ∀ n, major g n≤M)
    {p : ℂ} (hp : ‖p‖≤1/2) (B x : ℝ) :
    ‖profile g p (wallArgument B x)‖ ≤ M*(1+Real.exp (2*(B-x))) := by
  let w := wallArgument B x
  have hw := wallArgument_mem B x
  have hs := (hasSum_geometric_of_lt_one hw.1.le hw.2).mul_left M
  have he : (1-w)⁻¹ = 1+Real.exp (2*(B-x)) := by
    dsimp [w,wallArgument]
    rw [show 2*(B-x)=-(2*(x-B)) by ring,Real.exp_neg]
    field_simp; ring
  have hh := tsum_of_norm_bounded (f:=fun n : ℕ => coeff g p n*(w:ℂ)^n) hs (fun n => by
    rw [norm_mul,norm_pow,Complex.norm_of_nonneg hw.1.le]
    exact mul_le_mul_of_nonneg_right ((coeff_bound hg hp n).trans (hM n)) (pow_nonneg hw.1.le _))
  change ‖profile g p (w:ℂ)‖≤M*(1-w)⁻¹ at hh
  rwa [he] at hh

theorem jost_growth {g : ℝ} (hg : 0≤g) (B : ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ p : ℂ, ‖p‖≤1/2 → ∀ x : ℝ,
      ‖rightJost g B p x‖ ≤ K*Real.exp (3*|x|) := by
  obtain ⟨M,hM⟩ := major_bounded hg
  have hM₀ : 0≤M := (by norm_num [major] : 0≤major g 0).trans (hM 0)
  refine ⟨M*(1+Real.exp (2*B)),by positivity,?_⟩
  intro p hp x
  have h₁ : ‖Complex.exp (I*p*(x:ℂ))‖ ≤ Real.exp |x| := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.I_mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    apply Real.exp_le_exp.mpr
    have ha := (Complex.abs_im_le_norm p).trans hp
    calc
      _ ≤ |(-p.im)*x| := le_abs_self _
      _ = |p.im| *|x| := by rw [abs_mul,abs_neg]
      _ ≤ |x| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have h₂ : Real.exp (2*(B-x)) ≤ Real.exp (2*B)*Real.exp (2*|x|) := by
    rw [←Real.exp_add];apply Real.exp_le_exp.mpr;linarith [neg_abs_le x]
  have h₃ : 1≤Real.exp (2*|x|) := Real.one_le_exp (by positivity)
  have h₄ := (profile_geometric hg hM hp B x).trans
    (mul_le_mul_of_nonneg_left (show 1+Real.exp (2*(B-x))≤(1+Real.exp (2*B))*Real.exp (2*|x|) by
      linarith) hM₀)
  rw [rightJost,norm_mul]
  calc
    _ ≤ Real.exp |x| *(M*((1+Real.exp (2*B))*Real.exp (2*|x|))) :=
      mul_le_mul h₁ h₄ (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [show 3*|x| = |x|+2*|x| by ring,Real.exp_add];ring

private theorem numerator_growth {g : ℝ} (hg : 0≤g) (B : ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ p : ℂ, ‖p‖≤1/2 → ∀ x : ℝ, 0≤x →
      ‖dirichletNumerator g B p x‖≤K*Real.exp (3*x) := by
  obtain ⟨M,hM,h⟩ := jost_growth hg B
  let K := 2*M^2*Real.exp (3*|2*B|)
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro p hp x hx
  have h0 : ‖rightJost g B p 0‖≤M := by simpa using h p hp 0
  have h1 := h p hp (2*B)
  have h2 : ‖rightJost g B p x‖≤M*Real.exp (3*x) := by simpa [abs_of_nonneg hx] using h p hp x
  have h3 : ‖rightJost g B p (2*B-x)‖≤M*(Real.exp (3*|2*B|)*Real.exp (3*x)) := by
    apply (h p hp _).trans
    gcongr
    rw [←Real.exp_add];apply Real.exp_le_exp.mpr
    linarith [abs_sub (2*B) x,abs_of_nonneg hx]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  apply ((add_le_add (mul_le_mul h0 h3 (norm_nonneg _) hM)
    (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)))).trans_eq
  dsimp [K];ring

/-- Uniformly exponentially bounded analytic integrands can be integrated
over the full half-line without losing momentum analyticity at threshold. -/
theorem analytic_halfline_of_exp_bound {f : ℂ→ℝ→ℂ}
    (hc : Continuous (fun z : MomDisk × ℝ => f z.1.1 z.2))
    (hd : ∀ x p, ‖p‖<1/2 → DifferentiableAt ℂ (fun k => f k x) p)
    {C : ℝ} (hb : ∀ p, ‖p‖<1/2 → ∀ x, 0≤x → ‖f p x‖≤C*Real.exp (-x)) :
    AnalyticAt ℂ (fun p => ∫ x in Ioi (0:ℝ), f p x) 0 := by
  let F := fun (N : ℝ) (p : ℂ) => ∫ x in (0:ℝ)..N, f p x
  let H := fun p : ℂ => ∫ x in Ioi (0:ℝ), f p x
  let U := ball (0:ℂ) (1/8:ℝ)
  have hn {p : ℂ} (hp : p∈U) : ‖p‖<1/8 := by simpa [U,mem_ball] using hp
  have hF : ∀ᶠ N : ℝ in atTop, DifferentiableOn ℂ (F N) U := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN p hp
    have hmap (z : {k : ℂ // ‖k‖<2*((1/8:ℝ≥0):ℝ)}) : ‖p+z.1‖<1/2 := by
      have h := z.2
      norm_num at h
      linarith [norm_add_le p z.1,hn hp]
    let m := fun z : {k : ℂ // ‖k‖<2*((1/8:ℝ≥0):ℝ)} => (⟨p+z.1,hmap z⟩:MomDisk)
    have hm : Continuous m := (continuous_const.add continuous_subtype_val).subtype_mk _
    have ha := analytic_parameter_integral (r:=(1/8:ℝ≥0)) (by norm_num) hN
      (f:=fun k x => f (p+k) x) (hc.comp ((hm.comp continuous_fst).prodMk continuous_snd)) (fun x k hk =>
        (hd x (p+k) (hmap ⟨k,hk⟩)).comp k (differentiableAt_const p |>.add differentiableAt_id))
    have ha' : AnalyticAt ℂ (fun k => F N (p+k)) (p-p) := by simpa [F] using ha
    have hz : AnalyticAt ℂ (F N) p := by
      apply (ha'.comp (f:=fun k : ℂ => k-p) (analyticAt_id.sub analyticAt_const)).congr
      filter_upwards with k
      simp
    exact hz.differentiableAt.differentiableWithinAt
  have hcon : TendstoUniformlyOn F H atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Tendsto (fun N : ℝ => C*Real.exp (-N)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
    filter_upwards [ht.eventually (gt_mem_nhds hε),eventually_ge_atTop (0:ℝ)] with N hN hN' p hp
    have hpn : ‖p‖<1/2 := by linarith [hn hp]
    have cfx : Continuous (f p) := hc.comp
      ((continuous_const (y:=(⟨p,hpn⟩:MomDisk))).prodMk continuous_id)
    have hi (a : ℝ) (ha : 0≤a) : IntegrableOn (f p) (Ioi a) :=
      ((integrableOn_exp_neg_Ioi a).const_mul C).mono' cfx.aestronglyMeasurable
        ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun x hx => hb p hpn x (ha.trans hx.le))
    have he : H p=F N p+∫ x in Ioi N, f p x := by
      dsimp only [H,F]
      rw [← Ioc_union_Ioi_eq_Ioi hN',setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((cfx.intervalIntegrable _ _).1) (hi N hN'),intervalIntegral.integral_of_le hN']
    rw [dist_eq_norm,he,add_sub_cancel_left]
    apply lt_of_le_of_lt _ hN
    have hh := norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi N).const_mul C)
      ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono (fun x hx => hb p hpn x (hN'.trans hx.le)))
    simpa only [integral_const_mul,integral_exp_neg_Ioi] using hh
  exact (hcon.tendstoLocallyUniformlyOn.differentiableOn hF isOpen_ball).analyticAt
    (isOpen_ball.mem_nhds (mem_ball_self (by norm_num) : (0:ℂ)∈U))

/-- A fixed high-enough cap has an explicitly integrable spatial tail. -/
theorem capped_exp4_bound {q B eig E : ℝ} {ψ dψ : ℝ→ℝ}
    (hB : 0≤B) (hq : max 6 (E+6)≤q) (h : CappedPreparation q B eig E ψ dψ) :
    ∃ K : ℝ, 0≤K ∧ ∀ x, 0≤x → ‖ψ x‖≤K*Real.exp (-(4*x)) := by
  have hq₀ := (le_max_left _ _).trans hq
  have hq' := (le_max_right _ _).trans hq
  let m := Real.sqrt (q^2-eig)
  have hE := h.eigen_le
  have hs : 0<q^2-eig := by nlinarith [sq_nonneg (q-3)]
  have hm : 0<m := Real.sqrt_pos.mpr hs
  have hm2 : m^2=q^2-eig := Real.sq_sqrt hs.le
  have hm4 : 4≤m := by nlinarith [sq_nonneg (q-3),sq_nonneg (m-4)]
  obtain ⟨_,hext⟩ := PoschlTeller.capped_decaying_branch h.toPreparedEnergy hB hm (fun x hx => by
    have eqn := h.equation x (hB.trans hx)
    simpa [PoschlTeller.cappedPotential,PoschlTeller.potential,min_eq_right hx,hm2] using eqn)
  let W := fun x : ℝ => ‖ψ x‖*Real.exp (4*x)
  have hW : Continuous W := h.cont.norm.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hB⟩ hW.continuousOn
  refine ⟨W b,by dsimp [W];positivity,?_⟩
  intro x hx
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos (4*x))]
  · by_cases hxb : x≤B
    · exact hmax ⟨hx,hxb⟩
    · have hd := hext x (le_of_not_ge hxb)
      rw [hd,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc,←Real.exp_add]
      apply le_trans _ (hmax (right_mem_Icc.mpr hB))
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hm4) (sub_nonneg.mpr (le_of_not_ge hxb))])

/-- Spatial overlap of the full half-line preparation with the canonical
Dirichlet solution. -/
def fullRegularOverlap (g B : ℝ) (ψ : ℝ→ℝ) (p : ℂ) : ℂ :=
  ∫ x in Ioi (0:ℝ), regularValue g B p x*(ψ x:ℂ)

theorem fullRegularOverlap_analytic {g : ℝ} (hg : 0<g) (B : ℝ) {ψ : ℝ→ℝ}
    (hψ : Continuous ψ) {K : ℝ} (_hK : 0≤K) (hdec : ∀ x, 0≤x → ‖ψ x‖≤K*Real.exp (-(4*x))) :
    AnalyticAt ℂ (fullRegularOverlap g B ψ) 0 := by
  let f := fun p x => dirichletNumerator g B p x*(ψ x:ℂ)
  let N := fun p : ℂ => ∫ x in Ioi (0:ℝ),f p x
  obtain ⟨M,hM,hf⟩ := numerator_growth hg.le B
  have hj := jost_joint hg.le B
  have hfC : Continuous (fun z : MomDisk × ℝ => f (z.1:ℂ) z.2) :=
    (((hj.comp (continuous_fst.prodMk continuous_const)).mul
      (hj.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)))).sub
      ((hj.comp (continuous_fst.prodMk continuous_const)).mul hj)).mul
      (Complex.continuous_ofReal.comp (hψ.comp continuous_snd))
  have hN : AnalyticAt ℂ N 0 := by
    refine analytic_halfline_of_exp_bound (C:=M*K) hfC ?_ ?_
    · intro x p hp
      exact ((((rightJost_analytic_at hg.le B 0 hp).mul (rightJost_analytic_at hg.le B (2*B-x) hp)).sub
        ((rightJost_analytic_at hg.le B (2*B) hp).mul (rightJost_analytic_at hg.le B x hp))).mul
        analyticAt_const).differentiableAt
    · intro p hp x hx
      apply (norm_mul ..).le.trans
      rw [Complex.norm_real]
      apply (mul_le_mul (hf p hp.le x hx) (hdec x hx) (norm_nonneg _) (by positivity)).trans_eq
      rw [show -x=3*x+ -(4*x) by ring,Real.exp_add];ring
  apply (hN.div (wronskian_analytic_momentum hg B) (wronskian_zero_ne hg B)).congr
  filter_upwards with p
  change N p/wronskian g B p=fullRegularOverlap g B ψ p
  rw [fullRegularOverlap,div_eq_mul_inv]
  simp only [regularValue,div_eq_mul_inv,mul_right_comm (dirichletNumerator _ _ _ _) (wronskian _ _ _)⁻¹,
    integral_mul_const,N,f]

/-- The actual prepared point and survival densities, including the cap
outside the well, before multiplication by the energy threshold square root. -/
def fullSourceDensity (g B : ℝ) (ψ : ℝ→ℝ) (x : ℝ) (p : ℂ) : ℂ :=
  ∫ y in Ioi (0:ℝ), densityFactor g B x y p*(ψ y:ℂ)/(Real.pi:ℂ)

def fullSurvivalDensity (g B : ℝ) (ψ : ℝ→ℝ) (p : ℂ) : ℂ :=
  ∫ x in Ioi (0:ℝ), (ψ x:ℂ)*fullSourceDensity g B ψ x p

theorem fullSourceDensity_eq (g B : ℝ) (ψ : ℝ→ℝ) (x : ℝ) (p : ℂ) :
    fullSourceDensity g B ψ x p=regularValue g B p x*fullRegularOverlap g B ψ p /
      ((Real.pi:ℂ)*rightJost g B p 0*rightJost g B (-p) 0) := by
  let K := regularValue g B p x/((Real.pi:ℂ)*rightJost g B p 0*rightJost g B (-p) 0)
  have he (y : ℝ) : densityFactor g B x y p*(ψ y:ℂ)/(Real.pi:ℂ) =
      K * (regularValue g B p y*(ψ y:ℂ)) := by
    simp [K,densityFactor,div_eq_mul_inv,mul_inv_rev];ring
  simp only [fullSourceDensity,he,integral_const_mul,fullRegularOverlap,K,div_eq_mul_inv]
  ring

theorem fullSurvivalDensity_eq (g B : ℝ) (ψ : ℝ→ℝ) (p : ℂ) :
    fullSurvivalDensity g B ψ p = fullRegularOverlap g B ψ p ^2 /
      ((Real.pi:ℂ)*rightJost g B p 0*rightJost g B (-p) 0) := by
  let K := fullRegularOverlap g B ψ p/((Real.pi:ℂ)*rightJost g B p 0*rightJost g B (-p) 0)
  have he (x : ℝ) : (ψ x:ℂ)*fullSourceDensity g B ψ x p=K*(regularValue g B p x*(ψ x:ℂ)) := by
    rw [fullSourceDensity_eq];dsimp [K];ring
  simp only [fullSurvivalDensity,he,integral_const_mul,K,fullRegularOverlap];ring

theorem fullRegularOverlap_zero (q B : ℝ) (ψ : ℝ→ℝ) :
    fullRegularOverlap (q^2) B ψ 0=(capOverlap q B ψ:ℂ) := by
  unfold fullRegularOverlap capOverlap
  rw [←integral_complex_ofReal]
  simp only [Complex.ofReal_mul,regularValue_zero_isReal]

theorem jost_exp_bound_integrable {g : ℝ} (hg : 0≤g) (B : ℝ) {ψ : ℝ→ℝ} (hψ : Continuous ψ)
    {K : ℝ} (_hK : 0≤K) (hdec : ∀ x, 0≤x → ‖ψ x‖≤K*Real.exp (-(4*x))) {p : ℂ} (hp : ‖p‖<1/2) :
    IntegrableOn (fun x => rightJost g B p x*(ψ x:ℂ)) (Ioi 0) := by
  obtain ⟨M,hM,hf⟩ := jost_growth hg B
  have hj := (jost_joint hg B).comp ((continuous_const (y:=(⟨p,hp⟩:MomDisk))).prodMk continuous_id)
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (M*K)).mono'
    ((hj.mul (Complex.continuous_ofReal.comp hψ)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  change ‖rightJost g B p x*(ψ x:ℂ)‖ ≤ _
  rw [norm_mul,Complex.norm_real]
  have hb := hf p hp.le x
  rw [abs_of_pos hx] at hb
  apply (mul_le_mul hb (hdec x hx.le) (norm_nonneg _) (by positivity)).trans_eq
  rw [show -x=3*x+ -(4*x) by ring,Real.exp_add];ring

/-- At every sufficiently high fixed barrier the full capped state has
analytic nonzero survival and point-observation threshold factors. -/
theorem capped_momentum_germs {q c eig E : ℝ} {ψ dψ : ℝ→ℝ}
    (hc : 0<c) (hq : max 6 (E+6)≤q) (hB : preparationRadius c E≤Real.log (c*q))
    (h : CappedPreparation q (Real.log (c*q)) eig E ψ dψ) :
    let g := q^2
    let B := Real.log (c*q)
    (AnalyticAt ℂ (fullSurvivalDensity g B ψ) 0 ∧ fullSurvivalDensity g B ψ 0≠0) ∧
      ∀ x : ℝ, 0<x → AnalyticAt ℂ (fullSourceDensity g B ψ x) 0 ∧ fullSourceDensity g B ψ x 0≠0 := by
  let g := q^2
  let B := Real.log (c*q)
  have hq' : max 4 (E+4)≤q := by apply max_le <;> linarith [le_max_left 6 (E+6),le_max_right 6 (E+6)]
  have hg : 0<g := sq_pos_of_pos (by linarith [(le_max_left _ _).trans hq'])
  have hB' : 0≤B := (show 0≤preparationRadius c E from zero_le_one.trans (le_max_left ..)).trans hB
  obtain ⟨K,hK,hdec⟩ := capped_exp4_bound hB' hq h
  have hO := fullRegularOverlap_analytic hg B h.cont hK hdec
  have hE := h.eigen_pos.le.trans h.eigen_le
  have hOp : 0<capOverlap q B ψ := lt_of_lt_of_le (by positivity) (capped_overlap_bounds hc hq' hB h).2.1
  have hOn : fullRegularOverlap g B ψ 0≠0 := by rw [fullRegularOverlap_zero];exact Complex.ofReal_ne_zero.mpr hOp.ne'
  let D := fun p : ℂ => (Real.pi:ℂ)*rightJost g B p 0*rightJost g B (-p) 0
  have hJ := rightJost_analytic_momentum hg.le B 0
  have hJn : AnalyticAt ℂ (fun p : ℂ => rightJost g B (-p) 0) 0 := by
    simpa only [Function.comp_def] using
      (by simpa using hJ : AnalyticAt ℂ (fun p => rightJost g B p 0) (-(0:ℂ))).comp
        (f := fun p : ℂ => -p) analyticAt_id.neg
  have hD : AnalyticAt ℂ D 0 := (analyticAt_const.mul hJ).mul hJn
  have hD0 : D 0≠0 := by simp [D,Real.pi_ne_zero,rightJost_zero_ne hg.le B 0]
  constructor
  · change AnalyticAt ℂ (fullSurvivalDensity g B ψ) 0 ∧ _
    rw [show fullSurvivalDensity g B ψ=(fun k => fullRegularOverlap g B ψ k^2/D k) by funext k;exact fullSurvivalDensity_eq _ _ _ _]
    exact ⟨(hO.pow 2).div hD hD0,div_ne_zero (pow_ne_zero _ hOn) hD0⟩
  intro x hx
  have hN : AnalyticAt ℂ (fun p : ℂ => dirichletNumerator g B p x) 0 :=
    ((rightJost_analytic_momentum hg.le B 0).mul (rightJost_analytic_momentum hg.le B (2*B-x))).sub
      ((rightJost_analytic_momentum hg.le B (2*B)).mul (rightJost_analytic_momentum hg.le B x))
  have hr : AnalyticAt ℂ (fun p : ℂ => regularValue g B p x) 0 :=
    hN.div (wronskian_analytic_momentum hg B) (wronskian_zero_ne hg B)
  have hr₀ : regularValue g B 0 x≠0 := div_ne_zero (dirichletNumerator_zero_ne hg B hx) (wronskian_zero_ne hg B)
  change AnalyticAt ℂ (fullSourceDensity g B ψ x) 0 ∧ _
  rw [show fullSourceDensity g B ψ x=(fun k => regularValue g B k x*fullRegularOverlap g B ψ k/D k) by funext k;exact fullSourceDensity_eq _ _ _ _ _]
  exact ⟨(hr.mul hO).div hD hD0,div_ne_zero (mul_ne_zero hr₀ hOn) hD0⟩

/-- True real-energy window Fourier tails for both the noncompact survival
preparation and every interior point observation. -/
theorem capped_fourier_endpoint {q c eig E : ℝ} {ψ dψ : ℝ→ℝ}
    (hc : 0<c) (hq : max 6 (E+6)≤q) (hB : preparationRadius c E≤Real.log (c*q))
    (h : CappedPreparation q (Real.log (c*q)) eig E ψ dψ) :
    let property := fun D : ℂ→ℂ => fourierLead (D 0)≠0 ∧ ∃ ε : ℝ, 0<ε ∧ ∀ ℓ : ℝ, 0<ℓ → ℓ≤ε →
      Tendsto (fun t : ℝ => t^(3/2:ℝ) • windowFourier (D ∘ rootEnergy) ℓ t) atTop (𝓝 (fourierLead (D 0)))
    property (fullSurvivalDensity (q^2) (Real.log (c*q)) ψ) ∧
      ∀ x : ℝ, 0<x → property (fullSourceDensity (q^2) (Real.log (c*q)) ψ x) := by
  obtain ⟨hs,hp⟩ := capped_momentum_germs hc hq hB h
  exact ⟨⟨(fourierLead_ne_zero_iff _).2 hs.2,fourier_analytic_momentum_endpoint hs.1⟩,
    fun x hx => ⟨(fourierLead_ne_zero_iff _).2 (hp x hx).2,fourier_analytic_momentum_endpoint (hp x hx).1⟩⟩

end ABCFormal.PoschlSeries
