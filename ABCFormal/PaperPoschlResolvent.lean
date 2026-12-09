import ABCFormal.PaperPoschl
import ABCFormal.PaperGreenCompact
import ABCFormal.PoschlPhysicalDensity
import ABCFormal.PoschlCapTransform

/-! The Gauss outgoing solution represents the resolvent of the open
Dirichlet Pöschl–Teller Hamiltonian. The source and the observation point
may lie on either side of the crest. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Complex MeasureTheory Set Filter Twilight MovingGreen ProfileBasis
open scoped Topology Interval ENNReal

theorem scatteringPotential_memLp {g : ℝ} (hg : 0 ≤ g) (B : ℝ) :
    MemLp (fun x => (scatteringPotential g B x : ℂ)) ∞ halfLineMeasure := by
  have hV : Continuous (scatteringPotential g B) :=
    continuous_const.div ((Real.continuous_cosh.comp (continuous_id.sub continuous_const)).pow 2)
      (fun x => pow_ne_zero 2 (Real.cosh_pos (x-B)).ne')
  apply memLp_top_of_bound (Complex.continuous_ofReal.comp hV).aestronglyMeasurable g
  refine Eventually.of_forall fun x => ?_
  change ‖(scatteringPotential g B x:ℂ)‖ ≤ g
  simp only [Complex.norm_real, Real.norm_eq_abs, scatteringPotential,
    abs_of_nonneg (div_nonneg hg (sq_nonneg _))]
  exact div_le_self hg (one_le_pow₀ (Real.one_le_cosh _))

private def regularState (g B : ℝ) (p : ℂ) : State (scatteringPotential g B) (p^2) :=
  let T := jostTransfer g B
  ⟨T.s (p^2),T.ds (p^2),
    continuous_iff_continuousAt.mpr fun x => (T.ode (p^2) x).1.continuousAt,
    continuous_iff_continuousAt.mpr fun x => (T.ode (p^2) x).2.1.continuousAt,
    fun x => (T.ode (p^2) x).1.hasDerivWithinAt,
    fun x => (T.ode (p^2) x).2.1.hasDerivWithinAt⟩

private def jostState {g : ℝ} (hg : 0≤g) (B : ℝ) {p : ℂ} (hp : -1<p.im) :
    State (scatteringPotential g B) (p^2) :=
  ⟨rightJost g B p, rightJostSlope g B p,
    continuous_iff_continuousAt.mpr fun x => (gauss_schrodinger_halfPlane hg B x hp).1.continuousAt,
    continuous_iff_continuousAt.mpr fun x => (gauss_schrodinger_halfPlane hg B x hp).2.continuousAt,
    fun x => (gauss_schrodinger_halfPlane hg B x hp).1.hasDerivWithinAt,
    fun x => (gauss_schrodinger_halfPlane hg B x hp).2.hasDerivWithinAt⟩

private theorem memLp_exponential_bound {f : ℝ → ℂ} (hf : Continuous f) {a : ℝ} (ha : 0<a)
    {C : ℝ} (h : ∀ᶠ x in atTop, ‖f x‖ ≤ C*Real.exp (-(a*x))) :
    MemLp f 2 halfLineMeasure := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  let T := max R 0
  have ht : 0≤T := le_max_right .. 
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  have hc := (hf.norm.fun_pow 2).integrableOn_Icc (μ:=volume) (a:=0) (b:=T) |>.mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn (fun x : ℝ => ‖f x‖^2) (Ioi T) := by
    apply (((integrableOn_exp_mul_Ioi (by linarith : -(2*a)<0) T).const_mul (C^2)).mono'
      (hf.norm.fun_pow 2).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hh := hR x ((le_max_left R 0).trans (le_of_lt hx))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ‖f x‖^2 ≤ (C*Real.exp (-(a*x)))^2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ = C^2*Real.exp (-(2*a)*x) := by rw [mul_pow,← Real.exp_nat_mul]; congr 2; ring
  have htotal := hc.union htail
  rwa [Ioc_union_Ioi_eq_Ioi ht] at htotal

private theorem jost_exp_bound {g : ℝ} (hg : 0≤g) (B : ℝ) {p : ℂ} (hp : 0<p.im) :
    ∀ᶠ x : ℝ in atTop, ‖rightJost g B p x‖ ≤ 2*Real.exp (-(p.im*x)) := by
  have ht := (gauss_outgoing_halfPlane hg B (show -1<p.im by linarith)).norm
  filter_upwards [ht.eventually_lt_const (show ‖(1:ℂ)‖<2 by simp)] with x hx
  rw [norm_div,norm_exp] at hx
  have hphase : (I*p*(x:ℂ)).re = -(p.im*x) := by simp [Complex.mul_re]
  rw [hphase] at hx
  exact ((div_lt_iff₀ (Real.exp_pos _)).mp hx).le

private theorem graph_eigen_zero
    {H : HalfLineSpace →ₗ.[ℂ] HalfLineSpace} (hH : IsSelfAdjoint H)
    {u : HalfLineSpace} {z : ℂ} (hz : z.im≠0) (h : (u,z • u) ∈ H.graph) : u=0 := by
  classical
  obtain ⟨v,hv,hEq⟩ := H.mem_graph_iff.mp h
  have hs := LinearPMap.adjoint_isFormalAdjoint hH.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hH] at hs
  have hi := hs v v
  rw [hEq,hv,inner_smul_left,inner_smul_right] at hi
  change ((starRingEnd ℂ) z)*(@inner ℂ HalfLineSpace _ u u)=z*(@inner ℂ HalfLineSpace _ u u) at hi
  rw [inner_self_eq_norm_sq_to_K] at hi
  by_contra hn
  have hu := norm_pos_iff.mpr hn
  have hn' : ((‖u‖:ℝ):ℂ)^2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hu.ne')
  have hr := congrArg Complex.im (mul_right_cancel₀ hn' hi)
  simp only [Complex.conj_im] at hr
  exact hz (by linarith)

/-- The decaying solution cannot satisfy the wall condition at nonreal
energy. Thus the denominator of the Green kernel is obtained from the
potential alone. -/
theorem jost_nonreal_physical {g : ℝ} (hg : 0≤g) (B : ℝ) {p : ℂ}
    (hp : 0<p.im) (hz : (p^2).im ≠ 0) : rightJost g B p 0 ≠ 0 := by
  let o := jostState hg B (show -1<p.im by linarith)
  let u : Forced (scatteringPotential g B) (p^2) (0 : ℝ → ℂ) :=
    ⟨o.y,o.v,o.cy,o.cv,fun x _ => o.dy x,fun x _ => by simpa using o.dv x⟩
  have hu : MemLp u.y 2 halfLineMeasure := memLp_exponential_bound u.cy hp (jost_exp_bound hg B hp)
  intro hw
  have hh := PaperGreen.forced_graph (scatteringPotential_memLp hg B) u hw hu (MemLp.zero (p:=2))
  rw [MemLp.toLp_zero,add_zero] at hh
  have hn := graph_eigen_zero (PaperGreen.hamiltonian_selfAdjoint _ _) hz hh
  have hz' := hu.coeFn_toLp
  rw [hn] at hz'
  have hzero : o.y =ᵐ[halfLineMeasure] (fun _ => (0:ℂ)) := hz'.symm.trans (Lp.coeFn_zero ℂ 2 halfLineMeasure)
  have he := Measure.eqOn_open_of_ae_eq hzero isOpen_Ioi o.cy.continuousOn continuousOn_const
  have ht : ∀ᶠ x : ℝ in atTop, rightJost g B p x / Complex.exp (I*p*x) = 0 :=
    (eventually_gt_atTop (0:ℝ)).mono fun x hx => by rw [show rightJost g B p x=0 from he hx,zero_div]
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' (ht.mono fun _ hj => hj.symm))
    (gauss_outgoing_halfPlane hg B (show -1<p.im by linarith)))

/-- The decaying solution cannot satisfy the wall condition anywhere on the
open upper momentum half-plane. On the imaginary axis the energy is negative
and nonnegativity of the Hamiltonian excludes an eigenvector. -/
theorem jost_upper_physical {g : ℝ} (hg : 0≤g) (B : ℝ) {p : ℂ} (hp : 0<p.im) :
    rightJost g B p 0 ≠ 0 := by
  by_cases hz : (p^2).im ≠ 0
  · exact jost_nonreal_physical hg B hp hz
  push Not at hz
  let o := jostState hg B (show -1<p.im by linarith)
  let u : Forced (scatteringPotential g B) (p^2) (0 : ℝ → ℂ) :=
    ⟨o.y,o.v,o.cy,o.cv,fun x _ => o.dy x,fun x _ => by simpa using o.dv x⟩
  have hu : MemLp u.y 2 halfLineMeasure := memLp_exponential_bound u.cy hp (jost_exp_bound hg B hp)
  intro hw
  have hh := PaperGreen.forced_graph (scatteringPotential_memLp hg B) u hw hu (MemLp.zero (p:=2))
  rw [MemLp.toLp_zero,add_zero] at hh
  obtain ⟨v,hv,hHv⟩ := (PaperGreen.hamiltonian _ (scatteringPotential_memLp hg B)).mem_graph_iff.mp hh
  dsimp only at hv hHv
  have hn : hu.toLp u.y = 0 := by
    by_contra hne
    have H := PaperGreen.hamiltonian_nonnegative _ (scatteringPotential_memLp hg B)
      (ae_of_all _ fun x => div_nonneg hg (sq_nonneg _)) v
    have hnormEq : (@inner ℂ HalfLineSpace _ (v:HalfLineSpace) (v:HalfLineSpace)).re =
        ‖(v:HalfLineSpace)‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) (v:HalfLineSpace)).symm
    rw [hHv,← hv,inner_smul_right,Complex.mul_re,hz,zero_mul,sub_zero,hnormEq] at H
    have hnorm := sq_pos_of_pos (norm_pos_iff.mpr (show (v:HalfLineSpace) ≠ 0 by rw [hv]; exact hne))
    have hRe : p.re=0 := by rw [pow_two,Complex.mul_im] at hz; nlinarith
    rw [pow_two,Complex.mul_re,hRe,zero_mul,zero_sub] at H
    exact (not_lt_of_ge H) (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hp hp)) hnorm)
  have hz' := hu.coeFn_toLp
  rw [hn] at hz'
  have hzero : o.y =ᵐ[halfLineMeasure] (fun _ => (0:ℂ)) := hz'.symm.trans (Lp.coeFn_zero ℂ 2 halfLineMeasure)
  have he := Measure.eqOn_open_of_ae_eq hzero isOpen_Ioi o.cy.continuousOn continuousOn_const
  have ht : ∀ᶠ x : ℝ in atTop, rightJost g B p x / Complex.exp (I*p*x) = 0 :=
    (eventually_gt_atTop (0:ℝ)).mono fun x hx => by rw [show rightJost g B p x=0 from he hx,zero_div]
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' (ht.mono fun _ hj => hj.symm))
    (gauss_outgoing_halfPlane hg B (show -1<p.im by linarith)))

/-- The Green integral solves the closed-operator resolvent equation for
every compact continuous source and every physical-sheet energy, nonreal or
negative. -/
theorem canonical_green_resolvent {g : ℝ} (hg : 0≤g) (B : ℝ) {p : ℂ}
    (hp : 0<p.im) {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    let H := PaperGreen.hamiltonian _ (scatteringPotential_memLp hg B)
    let F := (hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) hc).toLp f
    ∃ u : HalfLineSpace, (u,p^2 • u+F) ∈ H.graph ∧
      (u : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => ∫ y in Ioi (0:ℝ), canonicalGreen g B p x y*f y := by
  obtain ⟨R,hR,hsupp⟩ := compactSource_exists_positive_cutoff hc
  let o := jostState hg B (show -1<p.im by linarith)
  let s := regularState g B p
  let J := rightJost g B p 0
  have hi := (jostTransfer g B).initial (p^2)
  have h0 : s.y 0=0 := hi.1
  have h1 : s.v 0=1 := hi.2.1
  have hW : wedge o s 0 = J := by simp [wedge,h0,h1,o,jostState,J]
  let u := inside s o hf R 0 (jost_upper_physical hg B hp) hW
  have hw : u.y 0=0 := by simp [u,inside,left,h0]
  have ordered (x : ℝ) (hx : 0≤x) :
      (∫ y in Ioi (0:ℝ), canonicalGreen g B p x y*f y)=u.y x := by
    change (∫ y in Ioi (0:ℝ), (s.y (min x y)*o.y (max x y)/J)*f y) = _
    rw [PaperGreen.integrate_ordered s.y o.y s.cy o.cy J hf hR.le hsupp hx]
    simp only [u,inside,right,add_zero,J]
  let L := left s.y f R / J
  have hext (x : ℝ) (hx : R≤x) : u.y x = L*o.y x := by
    rw [←ordered x (hR.le.trans hx)]
    have heq : (fun y => canonicalGreen g B p x y * f y) =ᵐ[volume.restrict (Ioi (0:ℝ))]
        fun y => (o.y x/J)*(s.y y*f y) := by
      filter_upwards [] with y
      by_cases hy : y≤R
      · simp only [canonicalGreen,min_eq_right (hy.trans hx),max_eq_left (hy.trans hx)]
        change (s.y y * o.y x/J) * f y = _;ring
      · simp only [hsupp y (le_of_not_ge hy),mul_zero]
    rw [integral_congr_ae heq,integral_const_mul]
    have hcut : (∫ y in Ioi (0:ℝ), s.y y*f y) = left s.y f R := by
      rw [left,intervalIntegral.integral_of_le hR.le,← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y≤R <;> by_cases hy0 : 0<y
      · simp [hy0,hy]
      · simp [hy0]
      · simp [hy0,hy,hsupp y (le_of_not_ge hy)]
      · simp [hy0]
    rw [hcut];dsimp [L];ring
  have hu : MemLp u.y 2 halfLineMeasure := by
    apply memLp_exponential_bound u.cy hp (C:=‖L‖*2)
    filter_upwards [eventually_ge_atTop R,jost_exp_bound hg B hp] with x hx hj
    rw [hext x hx,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hj (norm_nonneg _)
  exact ⟨hu.toLp _,PaperGreen.forced_graph (scatteringPotential_memLp hg B) u hw hu
    (hf.memLp_of_hasCompactSupport hc),
    hu.coeFn_toLp.trans <| (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
      fun x hx => (ordered x hx.le).symm⟩



private theorem jost_plane_bound {g : ℝ} (hg : 0≤g) (B : ℝ) {p : ℂ} (hp : -1<p.im) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 0≤x → ‖rightJost g B p x‖ ≤ C*Real.exp (-(p.im*x)) := by
  let a := fun x : ℝ => rightJost g B p x / Complex.exp (I*p*x)
  have hc : Continuous a := (jostState hg B hp).cy.div (by fun_prop) (fun _ => Complex.exp_ne_zero _)
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((gauss_outgoing_halfPlane hg B hp).norm.eventually_lt_const (show ‖(1:ℂ)‖ < 2 by simp))
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=0) (b:=R)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 2,le_trans (by norm_num : (0:ℝ)≤2) (le_max_right ..),?_⟩
  intro x hx
  have h : ‖a x‖ ≤ max M 2 := by
    rcases le_total x R with hxR|hRx
    · exact (hM x ⟨hx,hxR⟩).trans (le_max_left ..)
    · exact (hR x hRx).le.trans (le_max_right ..)
  change ‖rightJost g B p x / Complex.exp (I*p*x)‖ ≤ _ at h
  rw [norm_div,norm_exp,show (I*p*(x:ℂ)).re = -(p.im*x) by simp [Complex.mul_re] ] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

/-- On the strip `0 < Im p < 1/2` the ordered Green kernel decays
exponentially away from the diagonal. -/
theorem kernel_exponential_bound {g : ℝ} (hg : 0≤g) (B : ℝ) {p : ℂ}
    (hp : 0<p.im) (hstrip : p.im<1/2) :
    ∃ C : ℝ, 0≤C ∧ ∀ x y : ℝ, 0≤x → 0≤y →
      ‖canonicalGreen g B p x y‖ ≤ C*Real.exp (-p.im*|x-y|) := by
  have hA : -1<p.im := by linarith
  have hM : -1<(-p).im := by simp only [neg_im]; linarith
  obtain ⟨P,hP,j⟩ := jost_plane_bound hg B hA
  obtain ⟨M,hM₀,m⟩ := jost_plane_bound hg B hM
  let J := rightJost g B p 0
  let L := rightJost g B (-p) 0
  let A := (‖L‖*P + ‖J‖*M) / ‖2*I*p‖
  have hA₀ : 0≤A := div_nonneg (by positivity) (norm_nonneg _)
  have hp0 : p≠0 := fun he => by simp [he] at hp
  have hS (x : ℝ) (hx : 0≤x) : ‖(jostTransfer g B).s (p^2) x‖ ≤ A*Real.exp (p.im*x) := by
    rw [← pairRegular_eq_transfer hg B x (by simpa [abs_of_pos hp] using hstrip) hp0,pairRegular,norm_div]
    calc
      _ ≤ (‖L‖*‖rightJost g B p x‖ + ‖J‖*‖rightJost g B (-p) x‖)/‖2*I*p‖ := by
        gcongr; exact (norm_sub_le ..).trans_eq (by simp [L,J])
      _ ≤ (‖L‖*(P*Real.exp (p.im*x))+‖J‖*(M*Real.exp (p.im*x)))/‖2*I*p‖ := by
        have h : ‖rightJost g B p x‖ ≤ P*Real.exp (p.im*x) := (j x hx).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hP)
        have h' : ‖rightJost g B (-p) x‖ ≤ M*Real.exp (p.im*x) := by simpa using m x hx
        gcongr
      _ = _ := by dsimp [A];ring
  refine ⟨A*P/‖J‖, by positivity,?_⟩
  intro x y hx hy
  have hphase : p.im*(min x y) - p.im*(max x y) = -p.im*|x-y| := by
    rw [←max_sub_min_eq_abs, max_comm y x, min_comm y x]; ring
  rw [canonicalGreen,norm_div,norm_mul]
  calc
    _ ≤ ((A*Real.exp (p.im*min x y))*(P*Real.exp (-(p.im*max x y))))/‖J‖ := by
      exact div_le_div_of_nonneg_right (mul_le_mul (hS _ (le_min hx hy))
        (j _ (hx.trans (le_max_left ..))) (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = A*P/‖J‖ * Real.exp (p.im*min x y-p.im*max x y) := by rw [sub_eq_add_neg,Real.exp_add]; ring
    _ = _ := by rw [hphase]

private theorem kernel_spatial_bound {g : ℝ} (hg : 0≤g) (B : ℝ) {p : ℂ}
    (hp : 0<p.im) (hstrip : p.im<1/2) :
    ∃ C : ℝ, 0≤C ∧ ∀ x y : ℝ, 0≤x → 0≤y →
      ‖canonicalGreen g B p x y‖ ≤ (C*Real.exp (-(p.im*x)))*Real.exp y := by
  obtain ⟨C,hC,h⟩ := kernel_exponential_bound hg B hp hstrip
  refine ⟨C,hC,fun x y hx hy => (h x y hx hy).trans ?_⟩
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  rcases le_total x y with hxy|hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hxy),mul_nonneg (show 0≤1-p.im by linarith) hy]
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    nlinarith [mul_nonneg (show 0≤1-p.im by linarith) hy]

/-- Each row of the Green kernel is continuous in the source variable. -/
theorem canonicalGreen_row_continuous {g : ℝ} (hg : 0≤g) (B : ℝ) {p : ℂ} (hp : -1<p.im) (x : ℝ) :
    Continuous (fun y => canonicalGreen g B p x y) := by
  let o := jostState hg B hp
  let s := regularState g B p
  exact ((s.cy.comp (continuous_const.min continuous_id)).mul
    (o.cy.comp (continuous_const.max continuous_id))).div_const _

private theorem split_positive_ray {f : ℝ → ℂ} (hi : IntegrableOn f (Ioi 0))
    {x : ℝ} (hx : 0≤x) :
    (∫ y in Ioi (0:ℝ), f y) = (∫ y in (0:ℝ)..x, f y) + ∫ y in Ioi x, f y := by
  rw [intervalIntegral.integral_of_le hx,←setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set (fun _ h => h.1)) (hi.mono_set (Ioi_subset_Ioi hx)),Ioc_union_Ioi_eq_Ioi hx]

/-- The same operator resolvent kernel acts on full, exponentially localized
sources. In particular, it retains the entire tail of a crest-capped state. -/
theorem canonical_green_integrable_resolvent {g : ℝ} (hg : 0≤g) (B : ℝ) {p : ℂ}
    (hp : 0<p.im) (hstrip : p.im<1/2) (hz : (p^2).im≠0) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (h2 : MemLp (fun x => (ψ x:ℂ)) 2 halfLineMeasure)
    (hW : IntegrableOn (fun y => Real.exp y * ‖ψ y‖) (Ioi 0)) :
    let H := PaperGreen.hamiltonian _ (scatteringPotential_memLp hg B)
    let F := h2.toLp (fun x => (ψ x:ℂ))
    ∃ u : HalfLineSpace, (u,p^2 • u+F) ∈ H.graph ∧
      (u : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => ∫ y in Ioi (0:ℝ), canonicalGreen g B p x y*(ψ y:ℂ) := by
  let o := jostState hg B (show -1<p.im by linarith)
  let s := regularState g B p
  let f := fun y => (ψ y:ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp hψ
  let J := rightJost g B p 0
  have hi := (jostTransfer g B).initial (p^2)
  have h0 : s.y 0=0 := hi.1
  have h1 : s.v 0=1 := hi.2.1
  have hw : wedge o s 0 = J := by simp [wedge,h0,h1,o,jostState,J]
  let t := ∫ y in Ioi (0:ℝ), o.y y*f y
  let u := inside s o hf 0 t (jost_nonreal_physical hg B hp hz) hw
  have hwall : u.y 0=0 := by simp [u,inside,left,h0]
  obtain ⟨C,hC,hbound⟩ := kernel_spatial_bound hg B hp hstrip
  let K := fun x y => canonicalGreen g B p x y * f y
  have cK (x : ℝ) : Continuous (K x) :=
    (((s.cy.comp (continuous_const.min continuous_id)).mul (o.cy.comp (continuous_const.max continuous_id))).div_const J).mul hf
  have bK (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
      ‖K x y‖ ≤ (C*Real.exp (-(p.im*x)))*(Real.exp y*‖ψ y‖) := by
    dsimp only [K];rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hbound _ _ hx hy) (norm_nonneg _)).trans_eq (by simp [f,mul_assoc])
  have iK (x : ℝ) (hx : 0≤x) : IntegrableOn (K x) (Ioi 0) :=
    (hW.const_mul _).mono' (cK x).aestronglyMeasurable ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
      fun y hy => bK _ _ hx hy.le)
  have io : IntegrableOn (fun y => o.y y*f y) (Ioi 0) :=
    fullWave_integrable hg B hψ hW (by linarith : -(1/2:ℝ)<p.im)
  have ordered (x : ℝ) (hx : 0≤x) : (∫ y in Ioi (0:ℝ),K x y) = u.y x := by
    have hlow : (∫ y in (0:ℝ)..x,K x y)=(o.y x/J)*left s.y f x := by
      rw [left,←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hx] at hy
      unfold K canonicalGreen
      simp only [min_eq_right hy.2,max_eq_left hy.2]
      change (s.y y * o.y x/J)*f y = _; ring
    have hhigh : (∫ y in Ioi x,K x y) = (s.y x/J)*(∫ y in Ioi x,o.y y*f y) := by
      rw [←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      unfold K canonicalGreen
      change x<y at hy
      simp only [min_eq_left hy.le,max_eq_right hy.le]
      change (s.y x * o.y y/J)*f y = _; ring
    have htail : right o.y f 0 t x = ∫ y in Ioi x, o.y y*f y := by
      dsimp only [right,t]
      rw [split_positive_ray io hx,intervalIntegral.integral_symm x 0]; ring
    rw [split_positive_ray (iK x hx) hx,hlow,hhigh]
    change _ = (o.y x*left s.y f x+s.y x*right o.y f 0 t x)/J
    rw [htail];ring
  have hu : MemLp u.y 2 halfLineMeasure := by
    apply memLp_exponential_bound u.cy hp (C:=C*∫ y in Ioi (0:ℝ), Real.exp y*‖ψ y‖)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [←ordered x hx]
    calc
      _ ≤ ∫ y in Ioi (0:ℝ), (C*Real.exp (-(p.im*x)))*(Real.exp y*‖ψ y‖) :=
        norm_integral_le_of_norm_le (hW.const_mul _) ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
          fun y hy => bK _ _ hx hy.le)
      _ = _ := by rw [integral_const_mul]; ring
  exact ⟨hu.toLp _,PaperGreen.forced_graph (scatteringPotential_memLp hg B) u hwall hu h2,
    hu.coeFn_toLp.trans <| (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
      fun x hx => (ordered x hx.le).symm⟩

end ABCFormal.PoschlSeries
