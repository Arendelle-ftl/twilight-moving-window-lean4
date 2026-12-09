import ABCFormal.PhysicalActionResult
import ABCFormal.PaperPoschlGroundDomain

/-! The physical envelope equations, with their positive weights and their
unique late roots, for both observations of one and the same preparation. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Real Set PoschlTeller
open scoped Topology

def IsLateEnvelope (a d γ X : ℝ) : Prop :=
  3<X ∧ a*exp (-X/2) = d*(γ/X)^(3/2:ℝ)

private theorem unique_from_ten {a d γ : ℝ→ℝ}
    (ha : ∀ q, 0≤a q) (hd : ∀ q, 0≤d q)
    (hg : ∀ᶠ q in atTop, 0<γ q)
    (hw : Tendsto (fun q => log (1/γ q)/(π*q)) atTop (𝓝 2))
    (hX : Tendsto (fun q => Action.lateRoot (Action.balanceData (a q) (d q) (γ q))/(π*q))
      atTop (𝓝 10)) :
    ∀ᶠ q in atTop, 0<a q ∧ 0<d q ∧
      ∀ x, IsLateEnvelope (a q) (d q) (γ q) x ↔
        x=Action.lateRoot (Action.balanceData (a q) (d q) (γ q)) := by
  have hS : Tendsto (fun q : ℝ => π*q) atTop atTop := tendsto_id.const_mul_atTop pi_pos
  have htail := (Action.coefficient_ten_iff hS hw).mp hX
  have hphys : ∀ᶠ q in atTop, 0<a q ∧ 0<d q ∧ 0<γ q := by
    filter_upwards [hg,htail.eventually_ne (by norm_num : (2:ℝ)≠0)] with q hγ h
    exact ⟨lt_of_le_of_ne (ha q) (fun hx => h (by simp [← hx])),
      lt_of_le_of_ne (hd q) (fun hx => h (by simp [← hx])), hγ⟩
  filter_upwards [hphys,Action.eventually_unique_envelope hS (by norm_num) hphys htail hw] with q h hU
  exact ⟨h.1,h.2.1,hU⟩

/-- Both observed magnitudes have their own unique solution of the actual
envelope equation, with the same potential, pole, and normalized initial
state. The limit is taken over height at fixed displacement parameter. -/
theorem physical_allowed_and_survival_crossings :
    ∀ᶠ c : ℝ in atTop, ∃ p : ℝ→ℂ, ∃ e : ℝ→ℝ, ∃ ψ dψ : ℝ→ℝ→ℝ,
      let B := fun q : ℝ => log (c*q)
      let r := fun q => turningRadius q (sqrt (((p q)^2).re))
      let γ := fun q => -2*((p q)^2).im
      let S := fun q => resonanceAction q (B q) (p q)
      let I := fun q => allowedEdge q (B q) (e q)
      let s := fun q => cappedSurvivalTwilight q c (p q) (ψ q)
      let v := fun q => cappedScaledTwilight q c (I q) (p q) (ψ q)
      (∀ᶠ q in atTop, 0<B q-r q ∧ B q-r q<B q+r q ∧ 0<γ q ∧ rightJost (q^2) (B q) (p q) 0=0 ∧
        deriv (wallValue q c) (p q)≠0 ∧
        CappedPreparation q (B q) (e q) (ABCFormal.CapShooting.energyUpper c) (ψ q) (dψ q) ∧
        CappedGroundRealization q (B q) (e q) (ψ q) (dψ q) ∧
        (∀ x, IsLateEnvelope ‖survivalPole q c (p q) (ψ q)‖
          ‖fourierLead (fullSurvivalDensity (q^2) (B q) (ψ q) 0)‖ (γ q) x ↔ x=s q) ∧
        (∀ x, IsLateEnvelope (cappedPoleNorm q c (I q) (p q) (ψ q))
          (cappedCutNorm q (B q) (I q) (ψ q)) (γ q) x ↔ x=v q)) ∧
      Tendsto (fun q => log (1/γ q)/S q) atTop (𝓝 2) ∧
      Tendsto (fun q => s q/S q) atTop (𝓝 10) ∧
      Tendsto (fun q => v q/S q) atTop (𝓝 10) := by
  obtain ⟨p₀,hpScale,hall⟩ := physical_capped_observables
  filter_upwards [hall,ground_above_wall hpScale,eventually_gt_atTop (0:ℝ)] with c hc hlow hcpos
  obtain ⟨hp₀,_,_,p,e,ψ,dψ,hp,hdata,hw,hs,hi,_⟩ := hc
  have hg := hdata.mono fun q H =>
    show 0 < -2*((p q)^2).im by
      rw [pow_two,Complex.mul_im]; nlinarith [mul_neg_of_pos_of_neg H.1 H.2.1]
  have hS := unique_from_ten (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hg hw hs
  have hI := unique_from_ten (fun _ => Real.sqrt_nonneg _)
    (fun _ => mul_nonneg (show 0 ≤ innerCutConstant by unfold innerCutConstant; positivity) (Real.sqrt_nonneg _))
    hg hw hi
  refine ⟨p,e,ψ,dψ,?_,poschl_resonance_action_scale hp₀ hp hw,poschl_resonance_action_scale hp₀ hp hs,
    poschl_resonance_action_scale hp₀ hp hi⟩
  have hB := (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hcpos)).eventually_ge_atTop 0
  have hq := (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0) :
    Tendsto (fun q : ℝ => q^2) atTop atTop).eventually_gt_atTop (ABCFormal.CapShooting.energyUpper c)
  filter_upwards [hdata,hg,hS,hI,hB,hq,turning_inside hcpos hlow hp] with q H hγ hS hI hb hq hturn
  have hpr := H.2.2.2.2.1
  exact ⟨hturn.1,by linarith only [hturn.2],hγ,H.2.2.1,H.2.2.2.1,hpr,capped_ground_realization hpr hb (hpr.eigen_le.trans_lt hq),
    hS.2.2,hI.2.2⟩

end ABCFormal.PoschlSeries
