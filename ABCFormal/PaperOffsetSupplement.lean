import ABCFormal.PaperOffset
import ABCFormal.PaperCriteriaDomain
import ABCFormal.PaperGreenCap

/-! The sine--exponential preparation of the offset rectangle. The same root and
normalizing integral are used in its projected jump and in its variational
and operator realizations. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Filter Real Set MeasureTheory Twilight ProfilePoleCap CapWave PaperCriteriaForm
open scoped Topology Interval ENNReal

/-- The elementary matching equation, before taking a high-barrier limit.
The last equivalence gives both existence and uniqueness in the first-mode interval. -/
theorem cap_matching_unique {q : ℝ} (hq : π < q) :
    let a := asymptoticReferenceRoot q
    a ∈ Ioo (π/2) π ∧ ∀ k ∈ Ioo (π/2) π,
      k * cos k = -barrierMomentum q k * sin k ↔ k = a := by
  let a := asymptoticReferenceRoot q
  have hq0 := pi_pos.trans hq
  obtain ⟨ha,hh⟩ := asymptoticReferenceRoot_spec hq0
  have hl := arcsin_lt_pi_div_two.mpr ((div_lt_one hq0).mpr (ha.2.trans hq))
  change a + arcsin (a/q) = π at hh
  refine ⟨⟨by linarith,ha.2⟩,fun k hk => ⟨fun hm => ?_,fun e => ?_⟩⟩
  · have hk0 := pi_div_two_pos.trans hk.1
    have hs := sin_pos_of_pos_of_lt_pi hk0 hk.2
    have hb := barrierMomentum_sq ((sq_le_sq₀ hk0.le hq0.le).mpr (hk.2.trans hq).le)
    have hsquare : k^2 = (q*sin k)^2 := by
      have eq2 := congrArg (fun t : ℝ => t^2) hm
      simp only [mul_pow,neg_sq] at eq2
      nlinarith [eq2,congrArg (fun t : ℝ => t*sin k^2) hb,
        congrArg (fun t : ℝ => k^2*t) (sin_sq_add_cos_sq k)]
    have hks := (sq_eq_sq₀ hk0.le (mul_pos hq0 hs).le).mp hsquare
    have hsin : k/q = sin (π-k) := by rw [sin_pi_sub,div_eq_iff hq0.ne',mul_comm]; exact hks
    apply (referencePhase_strictMono hq0).injective
    change k + arcsin (k/q) = a + arcsin (a/q)
    rw [hh,hsin,arcsin_sin (by linarith [pi_pos,hk.2]) (by linarith [hk.1])]
    ring
  · subst k
    obtain ⟨h₁,h₂⟩ := referenceRoot_trig hq0 ha.1 (ha.2.trans hq).le hh
    rw [h₁,h₂]
    ring

def plateauPotential (q x : ℝ) : ℝ := if 1 ≤ x then q^2 else 0

def capMode (a h : ℝ) (x : ℝ) : ℝ :=
  (sqrt (capNormSq a h))⁻¹ *
    (if 1 ≤ x then sin a * exp (-h*(x-1)) else sin (a*x))

def capVelocity (a h : ℝ) (x : ℝ) : ℝ :=
  (sqrt (capNormSq a h))⁻¹ *
    (if 1 ≤ x then -h*(sin a*exp (-h*(x-1))) else a*cos (a*x))

private theorem plateau_finite (q : ℝ) : ProfileTransfer.FiniteProfile (plateauPotential q) :=
  .glue 1 (.smooth continuous_const) continuous_const

theorem plateau_bounded (q : ℝ) : MemLp (plateauPotential q) ∞ μ := by
  apply memLp_top_of_bound (plateau_finite q).measurable.aestronglyMeasurable (q^2)
  apply Eventually.of_forall
  intro x
  unfold plateauPotential
  split <;> simp [Real.norm_eq_abs,sq_nonneg]

/-- Unit norm, matched Cauchy data, positivity and the Rayleigh bound for the
explicit sine--exponential state with its actual normalization. -/
theorem cap_positive_state {q : ℝ} (hq : π < q) :
    let a := asymptoticReferenceRoot q
    let h := barrierMomentum q a
    CapState (plateauPotential q) (a^2) (capMode a h) (capVelocity a h) := by
  let a := asymptoticReferenceRoot q
  let h := barrierMomentum q a
  obtain ⟨ha,hchar⟩ := cap_matching_unique hq
  have ha0 := pi_div_two_pos.trans ha.1
  have hq0 := pi_pos.trans hq
  have hl : a^2 < q^2 := (sq_lt_sq₀ ha0.le hq0.le).mpr (ha.2.trans hq)
  have hh : 0 < h := sqrt_pos.mpr (sub_pos.mpr hl)
  have hmo := (hchar a ha).mpr rfl
  let g := fun x : ℝ => sin (a*x)
  let j := fun x : ℝ => a*cos (a*x)
  have dg (x : ℝ) : HasDerivAt g (j x) x :=
    (((hasDerivAt_id x).const_mul a).sin).congr_deriv (by dsimp [j]; ring)
  have dj (x : ℝ) : HasDerivAt j ((0-a^2)*g x) x :=
    ((((hasDerivAt_id x).const_mul a).cos).const_mul a).congr_deriv (by dsimp [g]; ring)
  obtain ⟨N,_,hN,st,mass⟩ := normalize_robin (b:=1) (E:=a^2) (h:=h) (m:=q^2)
    (V:=fun _ => 0) (by norm_num) hh (by dsimp [h]; rw [barrierMomentum_sq hl.le]; ring)
    (.smooth continuous_const) (show Continuous g by dsimp [g]; fun_prop)
    (show Continuous j by dsimp [j]; fun_prop)
    (fun x _ => (dg x).hasDerivWithinAt) (fun x _ => (dj x).hasDerivWithinAt)
    (by simp [g]) (fun x hx => sin_pos_of_pos_of_lt_pi (mul_pos ha0 hx.1)
      (((mul_le_mul_of_nonneg_left hx.2 ha0.le).trans_eq (mul_one a)).trans_lt ha.2))
    (by dsimp [g,j]; simpa [mul_one] using (show a*cos a + h*sin a = 0 by linarith only [hmo]))
  rw [mass] at hN
  have hnorm : N=(sqrt (capNormSq a h))⁻¹ := by simpa [capNormSq_eq a hh,g] using hN
  change CapState (plateauPotential q) (a^2) (capMode a h) (capVelocity a h)
  have hpot : continueAt 1 (fun _ => 0) (fun _ => q^2) = plateauPotential q := rfl
  rw [hpot] at st
  unfold capMode capVelocity
  simpa [continueAt,g,j,hnorm] using! st

/-- The capped model's actual Hamiltonian on the half-line. -/
def plateauHamiltonian (q : ℝ) :=
  PaperGreen.hamiltonian (plateauPotential q) ((plateau_bounded q).ofReal (K:=ℂ))

/-- The very same normalized preparation is an eigenvector and attains the
minimum over the completed Dirichlet form domain (including complex tests). -/
theorem cap_ground_realization {q : ℝ} (hq : π < q) :
    let a := asymptoticReferenceRoot q
    let h := barrierMomentum q a
    let u := capMode a h
    let v := capVelocity a h
    (∃ U : HalfLineSpace, (U : ℝ → ℂ) =ᵐ[halfLineMeasure] (fun x => (u x:ℂ)) ∧
      ‖U‖=1 ∧ (U,((a^2:ℝ):ℂ) • U) ∈ (plateauHamiltonian q).graph) ∧
    (∃ z ∈ dirichletFormDomain, (z.1 : ℝ → ℝ) =ᵐ[μ] u ∧ (z.2 : ℝ → ℝ) =ᵐ[μ] v ∧
      (∫ x, (v x)^2 ∂μ) + (∫ x, plateauPotential q x * (u x)^2 ∂μ) = a^2) ∧
    ∀ A ∈ dirichletFormDomain, ∀ B ∈ dirichletFormDomain,
      a^2 * ((∫ x, (A.1 x)^2 ∂μ) + ∫ x, (B.1 x)^2 ∂μ) ≤
      ((∫ x, (A.2 x)^2 ∂μ) + ∫ x, (B.2 x)^2 ∂μ) +
      ((∫ x, plateauPotential q x*(A.1 x)^2 ∂μ) +
       ∫ x, plateauPotential q x*(B.1 x)^2 ∂μ) := by
  let a := asymptoticReferenceRoot q
  let h := barrierMomentum q a
  let u := capMode a h
  let v := capVelocity a h
  let A := (sqrt (capNormSq a h))⁻¹
  let V := plateauPotential q
  have st : CapState V (a^2) u v := cap_positive_state hq
  have ha := (cap_matching_unique hq).1
  have hh : 0 < h := sqrt_pos.mpr (sub_pos.mpr <|
    (sq_lt_sq₀ (pi_div_two_pos.trans ha.1).le (pi_pos.trans hq).le).mpr (ha.2.trans hq))
  have dec : Tendsto u atTop (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ => x-1) atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-1:ℝ) (tendsto_id : Tendsto (id:ℝ→ℝ) atTop atTop)
    have he := tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg (neg_neg_of_pos hh))
    have H := (he.const_mul (sin a)).const_mul A
    simp only [mul_zero] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simp [u,capMode,hx,A]
  obtain ⟨vi,pi',expectation⟩ := st.expectation (plateau_finite q) zero_le_one
    (fun x (hx : (1:ℝ)<x) => show V x=q^2 ∧ v x= -h*u x by
      simp only [V,plateauPotential,v,capVelocity,u,capMode,ite_eq_left hx.le]; exact ⟨trivial,by ring⟩) dec
  rw [integral_add vi pi'] at expectation
  have hu : MemLp u 2 μ :=
    (memLp_two_iff_integrable_sq st.cu.aestronglyMeasurable).mpr st.squareIntegrable
  have hv : MemLp v 2 μ :=
    (memLp_two_iff_integrable_sq st.cv.aestronglyMeasurable).mpr vi
  have hc := hu.ofReal (K:=ℂ)
  let U : HalfLineSpace := hc.toLp _
  have right (x : ℝ) (hx : 0 ≤ x) :
      HasDerivWithinAt u (v x) (Ici x) x ∧
      HasDerivWithinAt v ((V x-a^2)*u x) (Ici x) x := by
    rcases hx.eq_or_lt with hzero|hp
    · subst x
      have hleft : ∀ᶠ y in 𝓝 (0:ℝ), y < 1 := gt_mem_nhds zero_lt_one
      have hu0 : u =ᶠ[𝓝 0] (fun x => A*sin (a*x)) :=
        hleft.mono fun y hy => by simp [u,capMode,A,not_le.mpr hy]
      have hv0 : v =ᶠ[𝓝 0] (fun x => A*(a*cos (a*x))) :=
        hleft.mono fun y hy => by simp [v,capVelocity,A,not_le.mpr hy]
      have hd := (hasDerivAt_id (0:ℝ)).const_mul a
      refine ⟨((hd.sin.const_mul A).congr_of_eventuallyEq hu0).hasDerivWithinAt.congr_deriv ?_,
        (((hd.cos.const_mul a).const_mul A).congr_of_eventuallyEq hv0).hasDerivWithinAt.congr_deriv ?_⟩
      · norm_num [v,capVelocity,A]
      · norm_num [u,capMode,A]
    · exact ⟨(st.du x hp).Ici_of_Ioi,(st.dv x hp).Ici_of_Ioi⟩
  let Z : MovingGreen.Forced V ((a^2:ℝ):ℂ) (0:ℝ→ℂ) := {
    y x := u x
    v x := v x
    cy := Complex.continuous_ofReal.comp st.cu
    cv := Complex.continuous_ofReal.comp st.cv
    dy x hx := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x (right x hx).1
    dv x hx := by
      have d := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x (right x hx).2
      simpa [Function.comp_def] using d }
  have hg := PaperGreen.forced_graph ((plateau_bounded q).ofReal (K:=ℂ)) Z
    (by change (u 0:ℂ)=0; simp [st.wall]) hc (MemLp.zero (μ:=halfLineMeasure) (p:=2))
  rw [MemLp.toLp_zero,add_zero] at hg
  have hinner : @inner ℂ HalfLineSpace _ U U = ((∫ x, u x^2 ∂μ : ℝ):ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with x hx
    change U x = (u x:ℂ) at hx
    rw [hx,RCLike.inner_apply', Complex.conj_ofReal,Complex.ofReal_pow,pow_two]
  have hsq := norm_sq_eq_re_inner (𝕜:=ℂ) U
  rw [hinner,st.normalized,Complex.ofReal_one,RCLike.one_re] at hsq
  exact ⟨⟨U,hc.coeFn_toLp,by nlinarith [norm_nonneg U],hg⟩,
    ⟨(hu.toLp u,hv.toLp v),positive_mode_mem_dirichletFormDomain st dec hu hv,
      hu.coeFn_toLp,hv.coeFn_toLp,expectation⟩,
    fun _ h₁ _ h₂ => cap_rayleigh_complex_form_domain st (plateau_bounded q) h₁ h₂⟩

end ABCFormal.PaperOffset
