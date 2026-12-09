import ABCFormal.CapScalarResidue
import ABCFormal.CapPoleSpectrum

/-! The full normalized rectangular cap survival jump has its actual simple
first-pole residue. This identifies the pole amplitude entering the lifetime
count and the genuine threshold factor of the same prepared state. -/
noncomputable section
namespace ABCFormal.CapWave
open Filter Set Twilight Complex Square OffsetBranch OffsetResidue OffsetResult
open scoped Topology

private theorem pole_residue_cancel (k W T E C : ℂ)
    (hk : k ≠ 0) (hW : W ≠ 0) (hE : E ≠ 0) (hC : C ≠ 0) :
    -2*k*(k*W)*(T/(k*W))^2/(E*C) = -2*T^2/(E*W*C) := by
  field_simp [hk,hW,hE,hC]

set_option maxHeartbeats 900000 in
private theorem actual_jump_residue {s b L : ℝ} {k : ℂ} (hL : 0<L) (hq : 0<capHeight s b)
    (hk : k≠0) (hF : AnalyticAt ℂ (scaledOffset s L) (parameters s L b k))
    (hd : derivativeK s L (parameters s L b k)≠0) (hz : scaledOffset s L (parameters s L b k)=0)
    (hsl : k^2+(s:ℂ)^2∈slitPlane) (hsp : 1-((parameters s L b k).1.1*k)^2∈slitPlane)
    (hr : scaledBarrierRoot (parameters s L b k).1.1 k≠0)
    (hr1 : scaledBarrierRoot (parameters s L b k).1.1 k+1≠0)
    (hH : waveSin s L (parameters s L b k)≠0) (hK : |(exterior s k).im|<capK s b)
    (hn : 0<capNormSq (capA s b) (capK s b)) :
    Tendsto (fun t : ℂ => (k^2-t^2)*capJump s b L (capA s b) (capK s b) t)
      (𝓝[≠] k) (𝓝 (cappedResidue s L b k)) := by
  let σ := (parameters s L b k).1.1
  let r := scaledBarrierRoot σ
  let N := fun t : ℂ => exitWave σ (r t) t L
  have hσ : σ≠0 := one_div_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne')
  have hR : ContinuousAt r k := (analyticAt_scaledBarrierRoot_momentum hsp).continuousAt
  have hN0 : N k≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ) hr) hk) (Complex.exp_ne_zero _)
  have hN : ContinuousAt N k := (((continuousAt_const.mul hR).mul continuousAt_id).mul
    (Complex.continuous_exp.continuousAt.comp ((hR.div_const σ).mul continuousAt_const).neg))
  have hExit := (jost_exit_data (L:=L) hq hk hr hr1).1
  simp only [hz,zero_mul,zero_add] at hExit
  have hw : ∀ᶠ t in 𝓝 k, scaledOffset s L (parameters s L b t)=N t*(V s b L (t^2+(s:ℂ)^2)-
      I*exterior s t*U s b L (t^2+(s:ℂ)^2)) := by
    filter_upwards [continuousAt_id.eventually_ne hk,hR.eventually_ne hr,(hR.add continuousAt_const).eventually_ne hr1] with t ht hrt hr1t
    exact jost_wall_exit hq ht hrt hr1t
  have hres := capJump_energy_residue (s:=s) (b:=b) (L:=L) (a:=capA s b)
    (K:=capK s b) (k:=k) (N:=N) hL.le hk hF hd hz hsl hK hn.le hN hN0 hw hExit.symm
  have hC := Complex.ofReal_ne_zero.mpr hn.ne'
  rw [poleSpectrum_eq (a:=capA s b) hq hk hr hr1 hz hH hK,
    pole_residue_cancel k _ _ _ _ hk hH hd hC] at hres
  exact hres

/-- The normalized full cap has this signed energy residue on every branch
approaching the first mode and solving the scaled outgoing equation. -/
theorem capped_signed_residue_of_matching {s L : ℝ} {k : ℝ → ℂ}
    (hL : 0 < L) (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ)))
    (hscaled : ∀ᶠ b : ℝ in atTop, scaledOffset s L (parameters s L b (k b)) = 0) :
    ∀ᶠ b in atTop, Tendsto (fun t : ℂ => (k b^2-t^2)*capJump s b L (capA s b) (capK s b) t)
      (𝓝[≠] (k b)) (𝓝 (cappedResidue s L b (k b))) := by
  let v := fun b : ℝ => parameters s L b (k b)
  let v₀ := modeReference (Real.pi:ℂ)
  have hv : Tendsto v atTop (𝓝 v₀) := ((physical_parameters_tendsto hL).comp (physical_height_tendsto s)).prodMk_nhds hk
  have hsl := first_slit s
  have hF := (offset_mode_analytic (ℓ:=(L:ℂ)) hsl).eventually_analyticAt
  have hD := (derivativeK_continuous (L:=(L:ℂ)) hsl).eventually_ne
    (show derivativeK s L v₀≠0 by rw [derivativeK_base hsl];simp)
  have hH := (waveSin_continuous (L:=(L:ℂ)) hsl).eventually_ne
    (show waveSin s L v₀≠0 by simp [v₀,waveSin_base])
  have hu : ContinuousAt (fun v : BarrierParameters => 1-(v.1.1*v.2)^2) v₀ := by fun_prop
  have hsp := hu.eventually (isOpen_slitPlane.mem_nhds (by simp [v₀,modeReference,slitPlane] : 1-(v₀.1.1*v₀.2)^2∈slitPlane))
  have hr : ContinuousAt (fun v : BarrierParameters => scaledBarrierRoot v.1.1 v.2) v₀ :=
    hu.cpow continuousAt_const (by simp [v₀,modeReference,slitPlane])
  have hr0 := hr.eventually_ne (by simp [v₀,modeReference] : scaledBarrierRoot v₀.1.1 v₀.2≠0)
  have hr1 := (hr.add continuousAt_const).eventually_ne (by norm_num [v₀,modeReference] : scaledBarrierRoot v₀.1.1 v₀.2+1≠0)
  have hsk := ((hk.pow 2).add_const ((s:ℂ)^2)).eventually (isOpen_slitPlane.mem_nhds hsl)
  have hpe : Tendsto (fun b => exterior s (k b)) atTop (𝓝 (exterior s (Real.pi:ℂ))) :=
    (((analyticAt_id.pow 2).add analyticAt_const).cpow analyticAt_const hsl).continuousAt.tendsto.comp hk
  let M := |(exterior s (Real.pi:ℂ)).im|+1
  have hdom : ∀ᶠ b in atTop, |(exterior s (k b)).im|<capK s b := by
    filter_upwards [(Complex.continuous_im.continuousAt.tendsto.comp hpe).abs.eventually_lt_const
      (show |(exterior s (Real.pi:ℂ)).im|<M by dsimp [M];linarith),
      (cap_parameters_limit s).2.eventually_ge_atTop M] with b hm hn
    exact hm.trans_le hn
  have hk0 := hk.eventually_ne (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hn := (capNormSq_limit s).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hv.eventually hF,hv.eventually hD,hv.eventually hH,hv.eventually hsp,hv.eventually hr0,
    hv.eventually hr1,hsk,hdom,hk0,(physical_height_tendsto s).eventually_gt_atTop 0,hscaled,hn] with
    b ha hd hH hb hr hr1 ht hK hk hq hz hn
  exact actual_jump_residue hL hq hk ha hd hz ht hb hr hr1 hH hK hn

/-- Scalar survival for the complete capped first state in A/B. The same
physical branch has an actual energy residue tending to one and a late
envelope crossing in lifetime units with coefficient ten. -/
theorem physical_capped_scalar_twilight {s L : ℝ} (hs : 0≤s) (hL : 0<L) :
    ∃ k : ℝ→ℂ, Tendsto k atTop (𝓝 (Real.pi:ℂ)) ∧
      (∀ᶠ b in atTop, Tendsto (fun t : ℂ => (k b^2-t^2)*capJump s b L (capA s b) (capK s b) t)
        (𝓝[≠] (k b)) (𝓝 (cappedResidue s L b (k b)))) ∧
      Tendsto (fun b => cappedResidue s L b (k b)) atTop (𝓝 1) ∧
      Tendsto (fun b : ℝ => Action.lateRoot (Action.balanceData ‖cappedResidue s L b (k b)‖
        ‖fourierLead (capSurvivalFactor s b L (capA s b) (capK s b) 0)‖
        (outgoingEnergyWidth (k b)))/(b*L)) atTop (𝓝 10) := by
  obtain ⟨k,p,hk,hp,hdisp,_,hscaled,hz⟩ := exists_physical_offset_ground s L hL
  exact ⟨k,hk,capped_signed_residue_of_matching hL hk hscaled,
    capped_residue_limit hL hk,capped_scalar_envelope_of_matching hs hL hk hp (Eventually.of_forall hdisp) hz⟩

end ABCFormal.CapWave
