import ABCFormal.PaperGreenCap
import ABCFormal.PaperCriteriaDomain
import ABCFormal.GroundTransform

/-! The normalized crest-capped preparation is both an eigenvector of
the self-adjoint Dirichlet Hamiltonian and a minimizer over the completed
Dirichlet form domain. The potential is frozen at the crest, including the
whole exponential tail of the prepared mode. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Real Set Filter MeasureTheory Twilight PoschlTeller
open PaperCriteriaForm
open scoped Topology ENNReal

theorem crestPotential_memLp (q B : ℝ) : MemLp (cappedPotential q B) ∞ μ := by
  apply memLp_top_of_bound (cappedPotential_continuous q B).aestronglyMeasurable (q^2)
  refine Eventually.of_forall fun x => ?_
  rw [cappedPotential, PoschlTeller.potential, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),div_pow]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_cosh _))

def crestHamiltonian (q B : ℝ) :=
  PaperGreen.hamiltonian (cappedPotential q B) ((crestPotential_memLp q B).ofReal (K:=ℂ))

/-- The Hilbert-space vector and its form-domain representative have
the same given spatial function. Normalization refers to the full half-line. -/
def CappedGroundRealization (q B eig : ℝ) (u v : ℝ → ℝ) : Prop :=
  (∃ U : HalfLineSpace, (U : ℝ → ℂ) =ᵐ[halfLineMeasure] (fun x => (u x:ℂ)) ∧
    ‖U‖ = 1 ∧ (U,(eig:ℂ) • U) ∈ (crestHamiltonian q B).graph) ∧
  (∃ z ∈ dirichletFormDomain, (z.1 : ℝ → ℝ) =ᵐ[μ] u ∧ (z.2 : ℝ → ℝ) =ᵐ[μ] v ∧
    (∫ x, (v x)^2 ∂μ) + (∫ x, cappedPotential q B x*(u x)^2 ∂μ) = eig) ∧
  ∀ a ∈ dirichletFormDomain, ∀ b ∈ dirichletFormDomain,
    eig * ((∫ x, (a.1 x)^2 ∂μ) + ∫ x, (b.1 x)^2 ∂μ) ≤
      ((∫ x, (a.2 x)^2 ∂μ) + ∫ x, (b.2 x)^2 ∂μ) +
      ((∫ x, cappedPotential q B x*(a.1 x)^2 ∂μ) + ∫ x, cappedPotential q B x*(b.1 x)^2 ∂μ)

theorem capped_ground_realization {q B eig E : ℝ} {u v : ℝ → ℝ}
    (s : CappedPreparation q B eig E u v) (hB : 0 ≤ B) (hgap : eig < q^2) :
    CappedGroundRealization q B eig u v := by
  let V := cappedPotential q B
  have hu : MemLp u 2 μ := (memLp_two_iff_integrable_sq s.cont.aestronglyMeasurable).mpr s.mass_int
  have hv : MemLp v 2 μ := (memLp_two_iff_integrable_sq s.dcont.aestronglyMeasurable).mpr s.kin_int
  let hc := hu.ofReal (K:=ℂ)
  let U : HalfLineSpace := hc.toLp _
  have st : ProfilePoleCap.CapState V eig u v :=
    ⟨s.cont,s.dcont,s.wall,fun _ hx => s.strictPositive hx,
      fun x hx => (s.deriv x hx.le).hasDerivWithinAt,fun x hx => (s.equation x hx.le).hasDerivWithinAt,
      s.mass_int,s.normalized,fun _ hs hc' ht => s.rayleigh_core hs hc' ht⟩
  let Z : MovingGreen.Forced V (eig:ℂ) (0 : ℝ → ℂ) := {
    y x := u x
    v x := v x
    cy := Complex.continuous_ofReal.comp s.cont
    cv := Complex.continuous_ofReal.comp s.dcont
    dy x hx := (s.deriv x hx).ofReal_comp.hasDerivWithinAt
    dv x hx := by simpa [V] using (s.equation x hx).ofReal_comp.hasDerivWithinAt (s:=Ici x) }
  have hgr := PaperGreen.forced_graph ((crestPotential_memLp q B).ofReal (K:=ℂ)) Z
    (by change (u 0:ℂ)=0; simp [s.wall]) hc (MemLp.zero (μ:=halfLineMeasure) (p:=2))
  rw [MemLp.toLp_zero,add_zero] at hgr
  have hinner : @inner ℂ HalfLineSpace _ U U = ((∫ x, u x ^ 2 ∂μ : ℝ):ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with x hx
    change U x = (u x:ℂ) at hx
    rw [hx,RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_pow,pow_two]
  have hsq := norm_sq_eq_re_inner (𝕜:=ℂ) U
  rw [hinner,s.normalized,Complex.ofReal_one,RCLike.one_re] at hsq
  have hnorm : ‖U‖=1 := by nlinarith [norm_nonneg U]
  let m := sqrt (q^2-eig)
  have hm : 0<m := sqrt_pos.mpr (sub_pos.mpr hgap)
  have hm2 : m^2=q^2-eig := sq_sqrt (sub_nonneg.mpr hgap.le)
  have cap (x : ℝ) (hx : B≤x) : V x=q^2 := by simp [V,cappedPotential,PoschlTeller.potential,min_eq_right hx]
  obtain ⟨_,hext⟩ := capped_decaying_branch s.toPreparedEnergy hB hm (fun x hx => by
    have H := s.equation x (hB.trans hx)
    change HasDerivAt v ((V x-eig)*u x) x at H
    rwa [cap x hx, ← hm2] at H)
  let tail := fun x => u B * exp (-(m*(x-B)))
  have hdec : Tendsto u atTop (𝓝 0) := by
    have he := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_atTop_add_const_right atTop (-B) (tendsto_id : Tendsto (id:ℝ→ℝ) atTop atTop)).const_mul_atTop hm))
    apply (show Tendsto tail atTop (𝓝 0) by simpa [tail,sub_eq_add_neg] using he.const_mul (u B)).congr'
    exact (eventually_ge_atTop B).mono fun x hx => (hext x hx).symm
  have hvel (x : ℝ) (hx : B<x) : v x = -m*u x := by
    have hd : HasDerivAt tail (-m*tail x) x := by
      apply (((((hasDerivAt_id x).sub_const B).const_mul m).neg.exp).const_mul (u B)).congr_deriv
      dsimp [tail]; ring
    have hEq : u =ᶠ[𝓝 x] tail := (lt_mem_nhds hx).mono fun y hy => hext y hy.le
    rw [(s.deriv x (hB.trans hx.le)).unique (hd.congr_of_eventuallyEq hEq), hEq.eq_of_nhds]
  have hval := (st.expectation (.smooth (cappedPotential_continuous q B)) hB
    (fun x hx => ⟨cap x hx.le,hvel x hx⟩) hdec).2.2
  rw [integral_add s.kin_int s.pot_int] at hval
  exact ⟨⟨U,hc.coeFn_toLp,hnorm,hgr⟩,
    ⟨(hu.toLp u,hv.toLp v),positive_mode_mem_dirichletFormDomain st hdec hu hv,
      hu.coeFn_toLp,hv.coeFn_toLp,hval⟩,
    fun _ ha _ hb => cap_rayleigh_complex_form_domain st (crestPotential_memLp q B) ha hb⟩

/-- Directly from c>0 there is a family of normalized lowest eigenvectors
of the crest-capped Schrödinger operator at every sufficiently large height. -/
theorem exists_capped_ground_realization {c : ℝ} (hc : 0<c) :
    ∃ eig : ℝ→ℝ, ∃ u v : ℝ→ℝ→ℝ, ∀ᶠ q : ℝ in atTop,
      CappedPreparation q (log (c*q)) (eig q) (CapShooting.energyUpper c) (u q) (v q) ∧
      CappedGroundRealization q (log (c*q)) (eig q) (u q) (v q) := by
  obtain ⟨eig,u,v,h⟩ := exists_capped_preparation hc
  refine ⟨eig,u,v,?_⟩
  have hB := (tendsto_log_atTop.comp (Tendsto.const_mul_atTop hc tendsto_id)).eventually_ge_atTop 0
  have hQ := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) :
    Tendsto (fun q:ℝ => q^2) atTop atTop).eventually_gt_atTop (CapShooting.energyUpper c)
  filter_upwards [h,hB,hQ] with q ⟨hs,_⟩ hb hq
  exact ⟨hs,capped_ground_realization hs hb (hs.eigen_le.trans_lt hq)⟩

end ABCFormal.PoschlSeries
