import ABCFormal.PoschlCapTransform
import ABCFormal.PoschlCapEndpoint
import ABCFormal.PoschlFullFourier

/-! The full physical-energy continuum integral of the actual half-line
capped ground-state survival density, with no spatial or energy truncation. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Complex MeasureTheory ABCFormal.PoschlTeller
open scoped Topology Interval

theorem full_pair_density_germ {g : ℝ} (hg : 0<g) (B : ℝ) {ψ : ℝ→ℝ} (hψ : Continuous ψ)
    {K : ℝ} (hK : 0≤K) (hm : ∀ x, 0≤x → ‖ψ x‖≤K*Real.exp (-(4*x))) :
    ∀ᶠ p : ℂ in 𝓝 0, jostPairDensity g B (fullWaveProjection g B ψ) p=p*fullSurvivalDensity g B ψ p := by
  have hw := wronskian_analytic_momentum hg B
  have hj := rightJost_analytic_momentum hg.le B 0
  have hn : AnalyticAt ℂ (fun p => rightJost g B (-p) 0) 0 := by
    have H : AnalyticAt ℂ (fun p => rightJost g B p 0) (-(0:ℂ)) := by simpa using hj
    simpa only [Function.comp_def] using H.comp (f := fun p : ℂ => -p) analyticAt_id.neg
  filter_upwards [hw.continuousAt.eventually_ne (wronskian_zero_ne hg B),hj.continuousAt.eventually_ne (rightJost_zero_ne hg.le B 0),
    hn.continuousAt.eventually_ne (by simpa using rightJost_zero_ne hg.le B 0),
    continuous_norm.continuousAt.eventually_lt_const (by norm_num : ‖(0:ℂ)‖<1/2)] with p hW hJ hN hp
  have hi (p : ℂ) (hp : ‖p‖<1/2) := jost_exp_bound_integrable hg.le B hψ hK hm hp
  have he : rightJost g B (-p) 0*fullWaveProjection g B ψ p-rightJost g B p 0*fullWaveProjection g B ψ (-p)=
      (2*I*p)*fullRegularOverlap g B ψ p := by
    unfold fullWaveProjection fullRegularOverlap
    rw [←integral_const_mul,←integral_const_mul,←integral_sub ((hi p hp).const_mul _) ((hi (-p) (by simpa using hp)).const_mul _),
      ←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    exact (by linear_combination -(ψ x:ℂ)*(det_formula hg.le hp.le B x hW))
  rw [jostPairDensity,he,fullSurvivalDensity_eq]
  by_cases hp0 : p=0
  · simp [hp0]
  · have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    generalize fullRegularOverlap g B ψ p = a
    rw [mul_pow,mul_pow,mul_pow,Complex.I_sq]
    field_simp [hp0,hJ,hN,hπ]; ring_nf

/-- For the actual capped preparation the full positive-energy Fourier
amplitude has a nonzero t⁻³ᐟ² leading coefficient. -/
theorem capped_survival_full_fourier {q c eig E : ℝ} {ψ dψ : ℝ→ℝ}
    (hc : 0<c) (hq : max 6 (E+6)≤q) (hB : preparationRadius c E≤Real.log (c*q))
    (h : CappedPreparation q (Real.log (c*q)) eig E ψ dψ) :
    let g := q^2
    let B := Real.log (c*q)
    fourierLead (fullSurvivalDensity g B ψ 0) ≠ 0 ∧
      Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier
        (fun z => jostPairDensity g B (fullWaveProjection g B ψ) (rootEnergy z)) t) atTop
        (𝓝 (fourierLead (fullSurvivalDensity g B ψ 0))) := by
  let g := q^2
  let B := Real.log (c*q)
  have hb : 0≤B := (show 0≤preparationRadius c E from zero_le_one.trans (le_max_left ..)).trans hB
  obtain ⟨K,hK,hdec⟩ := capped_exp4_bound hb hq h
  obtain ⟨⟨hD,hn⟩,_⟩ := capped_momentum_germs hc hq hB h
  have hq₀ := (le_max_left _ _).trans hq
  have hg : 0<g := sq_pos_of_pos (by linarith)
  let m := Real.sqrt (q^2-eig)
  have hE := h.eigen_le
  have hq' := (le_max_right _ _).trans hq
  have hs : 0<q^2-eig := by nlinarith [sq_nonneg (q-3)]
  have hm := Real.sqrt_pos.mpr hs
  have hm2 : m^2=q^2-eig := Real.sq_sqrt hs.le
  have hm1 : 1<m := by nlinarith [sq_nonneg (q-3),sq_nonneg (m-1)]
  obtain ⟨_,hext⟩ := PoschlTeller.capped_decaying_branch h.toPreparedEnergy hb hm (fun x hx => by
    have H := h.equation x (hb.trans hx)
    change HasDerivAt dψ (m^2*ψ x) x
    change HasDerivAt dψ ((cappedPotential q B x-eig)*ψ x) x at H
    simpa [PoschlTeller.cappedPotential,PoschlTeller.potential,min_eq_right hx,hm2] using H)
  have hcap x (hx : B≤x) : ψ x=ψ B*Real.exp (-m*(x-B)) := by simpa [neg_mul] using hext x hx
  obtain ⟨C,hC,hhi⟩ := fullWaveProjection_high hg.le hb hm1 h.cont h.dcont h.deriv hcap
  have hiE : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0) := by
    apply ((integrableOn_exp_neg_Ioi 0).const_mul K).mono'
      ((Real.continuous_exp.mul h.cont.norm).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    simp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    calc
      _ ≤ Real.exp x*(K*Real.exp (-(4*x))) := mul_le_mul_of_nonneg_left (hdec x hx.le) (Real.exp_pos _).le
      _ = K*Real.exp (-(3*x)) := by rw [mul_left_comm,←Real.exp_add];congr 2;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [show 0<x from hx])) hK
  refine ⟨(fourierLead_ne_zero_iff _).mpr hn,?_⟩
  exact pair_full_endpoint hg.le B (fun p hp => fullWaveProjection_analytic hg.le B h.cont hiE (abs_lt.mp hp).1)
    hD (full_pair_density_germ hg B h.cont hK hdec) hC (fun p hp => hhi p (abs_le.mp hp).1)

end ABCFormal.PoschlSeries
