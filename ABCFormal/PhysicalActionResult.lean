import ABCFormal.ResonanceAction
import ABCFormal.PoschlPhysicalObservables
import ABCFormal.PoschlCapGreenFourier

/-! The two turning points are inside the physical domain, and for a single
normalized preparation the scalar, inner-window and crest-window limits use
the action computed at the real part of the selected pole energy. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Real Set PoschlTeller
open scoped Topology Interval

theorem ground_above_wall {p₀ : ℝ→ℝ}
    (h : Tendsto (fun c => p₀ c*log c) atTop (𝓝 π)) :
    ∀ᶠ c : ℝ in atTop, 2/c<p₀ c := by
  have hh : Tendsto (fun c : ℝ => 2*(log c/c)) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 2)
  filter_upwards [hh.eventually_lt_const (half_pos pi_pos),h.eventually (Ioi_mem_nhds (half_lt_self pi_pos)),
    eventually_gt_atTop (1:ℝ)] with c ha hb hc
  apply (mul_lt_mul_iff_left₀ (Real.log_pos hc)).mp
  calc
    2/c*log c = 2*(log c/c) := by ring
    _ < π/2 := ha
    _ < p₀ c*log c := hb

theorem turning_inside {c p₀ : ℝ} {p : ℝ→ℂ} (hc : 0<c) (hpc : 2/c<p₀)
    (hp : Tendsto p atTop (𝓝 (p₀:ℂ))) :
    ∀ᶠ q : ℝ in atTop, 0<log (c*q)-turningRadius q (sqrt (((p q)^2).re)) ∧
        0<turningRadius q (sqrt (((p q)^2).re)) := by
  let k := fun q => sqrt (((p q)^2).re)
  have hp₀ : 0<p₀ := (by positivity : 0<2/c).trans hpc
  have he : Tendsto (fun q => ((p q)^2).re) atTop (𝓝 (p₀^2)) := by
    simpa [Function.comp_def,←Complex.ofReal_pow] using Complex.continuous_re.continuousAt.tendsto.comp (hp.pow 2)
  have hk : Tendsto k atTop (𝓝 p₀) := by
    simpa [Function.comp_def,k,Real.sqrt_sq hp₀.le] using Real.continuous_sqrt.continuousAt.tendsto.comp he
  have hB := tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  filter_upwards [hk.eventually (Ioi_mem_nhds hpc),hk.eventually_lt_const (show p₀<p₀+1 by linarith),
    eventually_gt_atTop (p₀+1),hB.eventually_gt_atTop 0] with q hlow hu hq hb
  have hkp : 0<k q := (by positivity : 0<2/c).trans hlow
  have hqp := hkp.trans (hu.trans hq)
  obtain ⟨hr,hs⟩ := turningRadius_spec hkp (hu.trans hq)
  have hcut : c*q<2*cosh (log (c*q)) := by
    rw [cosh_eq,exp_log (mul_pos hc hqp)]
    linarith [Real.exp_pos (-(log (c*q)))]
  have ha : q/k q<cosh (log (c*q)) := by
    have hmiddle := (div_lt_iff₀ hc).mp hlow
    rw [div_lt_iff₀ hkp]
    nlinarith only [mul_lt_mul_of_pos_right hmiddle hqp, mul_lt_mul_of_pos_right hcut hkp]
  change 0 < log (c*q) at hb
  rw [← hs,Real.cosh_lt_cosh,abs_of_pos hr,abs_of_pos hb] at ha
  exact ⟨sub_pos.mpr ha,hr⟩

/-- The physical pole, the full capped ground, the nonzero all-energy
survival threshold, and all three envelope coefficients are for the same
family. Both turning points lie to the right of the Dirichlet wall. -/
theorem ground_twilight_actions :
    ∀ᶠ c : ℝ in atTop, ∃ p : ℝ→ℂ, ∃ eig : ℝ→ℝ, ∃ ψ dψ : ℝ→ℝ→ℝ,
      let B := fun q : ℝ => log (c*q)
      let S := fun q : ℝ => resonanceAction q (B q) (p q)
      let X := fun q R => cappedScaledTwilight q c R (p q) (ψ q)
      (∀ᶠ q : ℝ in atTop, 0<B q-turningRadius q (sqrt (((p q)^2).re)) ∧
        rightJost (q^2) (B q) (p q) 0=0 ∧ deriv (wallValue q c) (p q)≠0 ∧
        CappedPreparation q (B q) (eig q) (ABCFormal.CapShooting.energyUpper c) (ψ q) (dψ q) ∧
        fourierLead (fullSurvivalDensity (q^2) (B q) (ψ q) 0)≠0) ∧
      Tendsto (fun q => log (1/(-2*((p q)^2).im))/S q) atTop (𝓝 2) ∧
      Tendsto (fun q => cappedSurvivalTwilight q c (p q) (ψ q)/S q) atTop (𝓝 10) ∧
      Tendsto (fun q => X q (allowedEdge q (B q) (eig q))/S q) atTop (𝓝 10) ∧
      Tendsto (fun q => X q (B q)/S q) atTop (𝓝 9) := by
  obtain ⟨p₀,hp₀,hh⟩ := physical_capped_observables
  filter_upwards [hh,ground_above_wall hp₀,eventually_gt_atTop (0:ℝ)] with c hh hlow hc
  obtain ⟨hpp,_,_,p,eig,ψ,dψ,hp,hprops,hw,hs,ha,hc'⟩ := hh
  refine ⟨p,eig,ψ,dψ,?_,poschl_resonance_action_scale hpp hp hw,poschl_resonance_action_scale hpp hp hs,
    poschl_resonance_action_scale hpp hp ha,poschl_resonance_action_scale hpp hp hc'⟩
  let E := ABCFormal.CapShooting.energyUpper c
  have hB := tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  filter_upwards [hprops,turning_inside hc hlow hp,eventually_ge_atTop (max 6 (E+6)),
    hB.eventually_ge_atTop (preparationRadius c E)] with q H hturn hq hb
  exact ⟨hturn.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2.1,(fullCapFourier hc hq hb H.2.2.2.2.1).1⟩
end ABCFormal.PoschlSeries
