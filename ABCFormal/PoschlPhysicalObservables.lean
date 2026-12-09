import ABCFormal.PoschlSurvivalResolvent
import ABCFormal.PoschlCapEndpoint

/-! The first pole and the same normalized capped state in all three
observables. The scalar tail uses the phased Fourier coefficient and the
pole is the energy-residue of the doubly projected full-space resolvent. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace ABCFormal.PoschlSeries
open ABCFormal.PoschlTeller

theorem full_survival_fourier_norm (q B : ℝ) (ψ : ℝ→ℝ) :
    ‖fourierLead (fullSurvivalDensity (q^2) B ψ 0)‖ =
      innerCutConstant * ‖survivalZeroDensity q B ψ‖ := by
  have he : fullSurvivalDensity (q^2) B ψ 0 = survivalZeroDensity q B ψ/(π:ℂ) := by
    rw [fullSurvivalDensity_eq,fullRegularOverlap_zero,survivalZeroDensity_factor,neg_zero]
    ring
  have hphase : ‖Complex.exp (-(3*(π:ℂ)/4)*Complex.I)‖ = 1 := by
    rw [Complex.norm_exp];simp [Complex.mul_re]
  rw [he,fourierLead_phase,norm_mul,hphase,one_mul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ sqrt π / 2),norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  unfold innerCutConstant
  ring

def cappedSurvivalTwilight (q c : ℝ) (p : ℂ) (ψ : ℝ → ℝ) : ℝ :=
  Action.lateRoot (Action.balanceData ‖survivalPole q c p ψ‖
    ‖fourierLead (fullSurvivalDensity (q^2) (log (c*q)) ψ 0)‖ (-2*(p^2).im))

theorem capped_resolvent_residue {q c E eig : ℝ} {ψ dψ : ℝ→ℝ}
    (hq : max 6 (E+6)≤q) (hB : 0≤log (c*q))
    (h : CappedPreparation q (log (c*q)) eig E ψ dψ)
    {p : ℂ} (hp : ‖p‖<1/2) (hp0 : p ≠ 0)
    (hz : rightJost (q^2) (log (c*q)) p 0=0) (hd : deriv (wallValue q c) p ≠ 0) :
    Tendsto (fun k : ℂ => (p^2-k^2)*survivalResolvent q (log (c*q)) k ψ) (𝓝[≠] p)
      (𝓝 (survivalPole q c p ψ)) := by
  obtain ⟨K,hK,hdec⟩ := capped_exp4_bound hB hq h
  have hmajor := (integrableOn_exp_mul_Ioi (show (-3:ℝ)<0 by norm_num) 0).const_mul K
  have hi : IntegrableOn (fun x => exp x*ψ x) (Ioi 0) := by
    apply hmajor.mono' (Real.continuous_exp.mul h.cont).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    calc
      _ ≤ exp x*(K*exp (-(4*x))) := mul_le_mul_of_nonneg_left (hdec x hx.le) (exp_pos _).le
      _ = K*exp (-3*x) := by rw [mul_left_comm,←exp_add]; congr 2;ring
  exact survival_resolvent_residue (by linarith [(le_max_left 6 (E+6)).trans hq]) hp hp0 h.cont h.nonneg hi hz hd

/-- First near-real pole selected through the lowest positive limiting
wall zero, with its full scalar residue and all three envelope crossings.
The large-q limits use the very same branch p(q) and normalized state ψ(q).
Time is in lifetimes and the action scale is πq. -/
theorem physical_capped_observables :
    ∃ p₀ : ℝ → ℝ, Tendsto (fun c => p₀ c*log c) atTop (𝓝 π) ∧
      ∀ᶠ c : ℝ in atTop, 0<p₀ c ∧ p₀ c<1/2 ∧
        (∀ t : ℝ, 0≤t → t<p₀ c → ∃ δ : ℝ, 0<δ ∧ ∀ᶠ q : ℝ in atTop,
          ∀ z ∈ Metric.ball (t:ℂ) δ, rightJost (q^2) (log (c*q)) z 0 ≠ 0) ∧
        ∃ p : ℝ → ℂ, ∃ eig : ℝ → ℝ, ∃ ψ dψ : ℝ → ℝ → ℝ,
          Tendsto p atTop (𝓝 (p₀ c:ℂ)) ∧
          (∀ᶠ q : ℝ in atTop, (p q).re>0 ∧ (p q).im<0 ∧
            rightJost (q^2) (log (c*q)) (p q) 0=0 ∧ deriv (wallValue q c) (p q)≠0 ∧
            CappedPreparation q (log (c*q)) (eig q) (ABCFormal.CapShooting.energyUpper c) (ψ q) (dψ q) ∧
            Tendsto (fun k : ℂ => ((p q)^2-k^2)*survivalResolvent q (log (c*q)) k (ψ q)) (𝓝[≠] (p q))
              (𝓝 (survivalPole q c (p q) (ψ q)))) ∧
          Tendsto (fun q => log (1/(-2*((p q)^2).im))/(π*q)) atTop (𝓝 2) ∧
          Tendsto (fun q => cappedSurvivalTwilight q c (p q) (ψ q)/(π*q)) atTop (𝓝 10) ∧
          Tendsto (fun q => cappedScaledTwilight q c (allowedEdge q (log (c*q)) (eig q)) (p q) (ψ q)/(π*q)) atTop (𝓝 10) ∧
          Tendsto (fun q => cappedScaledTwilight q c (log (c*q)) (p q) (ψ q)/(π*q)) atTop (𝓝 9) := by
  obtain ⟨p₀,hp,h⟩ := exists_first_limiting_mode
  have hr : ∀ᶠ c : ℝ in atTop, 0<p₀ c ∧ p₀ c<1/2 ∧ limitingWall c (p₀ c)=0 ∧ deriv (limitingWall c) (p₀ c:ℂ)≠0 := h.mono fun c hc => ⟨hc.1,hc.2.1,hc.2.2.2.1,hc.2.2.2.2.1⟩
  have hsign := first_mode_nodeless hp hr
  refine ⟨p₀,hp,?_⟩
  filter_upwards [h,hsign,eventually_gt_atTop (0:ℝ)] with c hq hpos hc
  obtain ⟨hp0,hp1,hsmall,hwall,hder,hder0,hfirst⟩ := hq
  obtain ⟨r,_,p,hp₀,hbranch,hwidth⟩ := poles_of_simple_limit hc hp0 hp1 hwall hder
  obtain ⟨eig,ψ,dψ,hprep⟩ := exists_capped_preparation hc
  have hgap (t : ℝ) (ht : 0 ≤ t) (htp : t < p₀ c) : ∃ δ : ℝ, 0<δ ∧ ∀ᶠ q : ℝ in atTop, ∀ z∈Metric.ball (t:ℂ) δ, rightJost (q^2) (log (c*q)) z 0≠0 := by
    rcases ht.eq_or_lt with h|ht
    · subst t; exact jost_gap_zero hc hder0
    · have htn : ‖(t:ℂ)‖<1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using htp.trans hp1
      exact jost_gap_of_limiting_ne hc htn (fun ht₀ => htp.ne <| hfirst t ht (htp.trans hsmall).le ht₀)
  have hE : 0≤ABCFormal.CapShooting.energyUpper c := by unfold ABCFormal.CapShooting.energyUpper;positivity
  have hz := hbranch.mono fun _ hq => hq.2.2.2.1
  have hprep' := hprep.mono fun _ hq => hq.1
  have hN : ‖(p₀ c:ℂ)‖<1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp0]
  have hB := (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)).eventually_ge_atTop 0
  refine ⟨hp0,hp1,hgap,p,eig,ψ,dψ,hp₀,?_,hwidth,?_,capped_first_mode_envelopes hc hE hp0 hp1 hp₀ hz hprep' hpos⟩
  · filter_upwards [hbranch,hprep',hp₀.norm.eventually (gt_mem_nhds hN),hp₀.eventually_ne (Complex.ofReal_ne_zero.mpr hp0.ne'),
      hB,eventually_ge_atTop (max 6 (ABCFormal.CapShooting.energyUpper c+6))] with q ⟨_,hr,hi,hz,hd,_⟩ hpr hn hno hB hq
    exact ⟨hr,hi,hz,hd,hpr,capped_resolvent_residue hq hB hpr hn hno hz hd⟩
  · simpa only [cappedSurvivalTwilight,full_survival_fourier_norm] using
      capped_first_mode_survival hc hE hp0 hp1 hp₀ hz hprep' hpos

end ABCFormal.PoschlSeries
