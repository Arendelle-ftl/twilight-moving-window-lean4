import ABCFormal.CapActionResult

/-! The two normalized scalar preparations in the offset rectangle use the
same simple outgoing branch and the same resonance width. The threshold
coefficients include their full positive-energy Fourier integrals. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Filter Twilight OffsetBranch OffsetResult OffsetResidue CapWave
open scoped Topology

def capAmplitude (s L b : ℝ) (k : ℂ) := ‖cappedResidue s L b k‖
def capTail (s L b : ℝ) := ‖fourierLead (capSurvivalFactor s b L (capA s b) (capK s b) 0)‖
def capCount (s L b : ℝ) (k : ℂ) :=
  Action.lateRoot (Action.balanceData (capAmplitude s L b k) (capTail s L b)
    (outgoingEnergyWidth k))

/-- All four limits and both uniqueness statements for one and the same
energy pole, with the signed residues of the projected Green functions. -/
theorem common_scalar_crossings {s L : ℝ} (hs : 0≤s) (hL : 0<L) :
    ∃ k : ℝ → ℂ, Tendsto k atTop (𝓝 (Real.pi:ℂ)) ∧
    (∀ᶠ b in atTop, OffsetPole.denominator (k b) (exterior s (k b))
      (rightBarrierRoot b (exterior s (k b))) L = 0) ∧
    Tendsto (fun b => outgoingEnergyWidth (k b)*b^2*Real.exp (2*b*L)) atTop
      (𝓝 (16*Real.pi^2*Real.sqrt (Real.pi^2+s^2))) ∧
    (∀ᶠ b in atTop, let v := parameters s L b (k b)
      Tendsto (fun j : ℂ => (k b^2-j^2)*projectedGreen s L v.1 j)
        (𝓝[≠] (k b)) (𝓝 (groundPole s L v))) ∧
    (∀ᶠ b in atTop, Tendsto (fun j : ℂ => (k b^2-j^2)*capJump s b L (capA s b) (capK s b) j)
      (𝓝[≠] (k b)) (𝓝 (cappedResidue s L b (k b)))) ∧
    Tendsto (fun b => poleModulus s L b (k b)) atTop (𝓝 1) ∧
    Tendsto (fun b => capAmplitude s L b (k b)) atTop (𝓝 1) ∧
    (∀ᶠ b in atTop, 0 < outgoingEnergyWidth (k b) ∧
      (∀ x, crossing (poleModulus s L b (k b)) (tailModulus s b L) (outgoingEnergyWidth (k b)) x
        ↔ x = lifetimeCount s L b (k b)) ∧
      (∀ x, crossing (capAmplitude s L b (k b)) (capTail s L b) (outgoingEnergyWidth (k b)) x
        ↔ x = capCount s L b (k b))) ∧
    Tendsto (fun b => lifetimeCount s L b (k b)/(b*L)) atTop (𝓝 10) ∧
    Tendsto (fun b => capCount s L b (k b)/(b*L)) atTop (𝓝 10) ∧
    Tendsto (fun b => lifetimeCount s L b (k b)/(Real.sqrt (b^2-(k b^2).re-s^2)*L))
      atTop (𝓝 10) ∧
    Tendsto (fun b => capCount s L b (k b)/(Real.sqrt (b^2-(k b^2).re-s^2)*L))
      atTop (𝓝 10) := by
  obtain ⟨k,hk,hscaled,hwall,hres,hamp,hw,hbox,hX⟩ :=
    fixed_width_ground_envelope_with_scaled hs hL
  let p := fun b : ℝ => exterior (s:ℂ) (k b)
  have hp : Tendsto p atTop (𝓝 (Real.sqrt (Real.pi^2+s^2):ℂ)) := by
    have ha : AnalyticAt ℂ (exterior (s:ℂ)) (Real.pi:ℂ) :=
      ((analyticAt_id.pow 2).add analyticAt_const).cpow analyticAt_const (first_slit s)
    simpa only [Function.comp_def, p, exterior_real] using ha.continuousAt.tendsto.comp hk
  have hdisp : ∀ᶠ b in atTop, p b^2 = k b^2+(s:ℂ)^2 :=
    Eventually.of_forall (fun b => exterior_sq s (k b))
  have hc : Tendsto (fun b => capCount s L b (k b)/(b*L)) atTop (𝓝 10) :=
    capped_scalar_envelope_of_matching hs hL hk hp hdisp hwall
  have hcap : Tendsto (fun b => capAmplitude s L b (k b)) atTop (𝓝 1) := by
    simpa [capAmplitude] using (capped_residue_limit (s:=s) hL hk).norm
  have hscale : Tendsto (fun b : ℝ => b*L) atTop atTop := tendsto_id.atTop_mul_const hL
  have hbig : Tendsto (fun b => capCount s L b (k b)) atTop atTop := by
    apply (Tendsto.pos_mul_atTop (by norm_num : (0:ℝ)<10) hc hscale).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    exact div_mul_cancel₀ _ (mul_pos hb hL).ne'
  have hg : ∀ᶠ b in atTop, 0 < outgoingEnergyWidth (k b) := by
    have hp0 : 0 < Real.sqrt (Real.pi^2+s^2) := by positivity
    have hre := (Complex.continuous_re.tendsto _).comp hp
    filter_upwards [hre.eventually (lt_mem_nhds hp0),hdisp,hwall] with b hb hdb hwb
    exact OffsetPole.width_pos hL.le hb hdb (rightBarrierRoot_sq b (p b)) hwb
  refine ⟨k,hk,hwall,hw,hres,capped_signed_residue_of_matching hL hk hscaled,hamp,hcap,?_,hX,hc,
    square_resonance_action_scale hL hk hX,square_resonance_action_scale hL hk hc⟩
  filter_upwards [hg,hbox,hbig.eventually_gt_atTop 3,
    hcap.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
    capped_first_full_endpoints hs hL (show (0:ℝ)<1 by norm_num)] with b hγ hb hxc hA hEnd
  have hd : 0 < capTail s L b := norm_pos_iff.mpr hEnd.2.1
  have he := Action.lateRoot_spec_of_gt hxc
  refine ⟨hγ,hb,fun x => ?_⟩
  constructor
  · rintro ⟨hx,heq⟩
    exact Action.balance_strictMonoOn.injOn hx.le hxc.le
      (((Action.envelope_iff hA hd hγ (by linarith : 0<x)).mp heq).trans he.symm)
  · rintro rfl
    exact ⟨hxc,(Action.envelope_iff hA hd hγ (by linarith)).mpr he⟩

/-- Lemma 7.2, uniformly over every detector in the closed well. Multiplying
a spectral density by π‖Δ‖ removes its common denominator. -/
theorem high_energy_numerators {s b L a K : ℝ} (hK : 0 < K)
    (hN : 0 < Real.sqrt (capNormSq a K))
    (hdisp : b^2-K^2=a^2+s^2) (hmatch : a*Real.cos a = -K*Real.sin a) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ z : ℂ, R ≤ z.re → |z.im| ≤ 1 →
      1/2 ≤ ‖Square.delta s b L z‖ ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
      (Real.pi * ‖Square.delta s b L z‖) *
        (‖energySqrt z * (2*Square.survivalFactor s b L z)‖ +
         ‖energySqrt z * capSurvivalFactor s b L a K z‖ +
         ‖energySqrt z * capPointFactor s b L x a K z‖) ≤ C/z.re^2 := by
  obtain ⟨R₀,C₀,hR₀,hC₀,hbox⟩ := Square.high_strip_two_sided s b L
  obtain ⟨R₁,C₁,_,hC₁,hcap⟩ :=
    cap_high_uniform_of_identity (L := L) 1 hK hN (capSpectrum_identity hK hdisp hmatch)
  refine ⟨max R₀ R₁, Real.pi*(3/2)*(C₀+C₁+C₁),
    hR₀.trans (le_max_left ..), by positivity, fun z hz hi => ?_⟩
  obtain ⟨hd,hu,hIb⟩ := hbox z ((le_max_left ..).trans hz) hi
  refine ⟨hd,fun x hx => ?_⟩
  have hx' : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  obtain ⟨_,hIx,hIc⟩ := hcap x hx' z ((le_max_right ..).trans hz) hi
  calc
    _ ≤ (Real.pi*(3/2))*(C₀/z.re^2+C₁/z.re^2+C₁/z.re^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu Real.pi_pos.le)
        (add_le_add (add_le_add hIb hIc) hIx) (by positivity) (by positivity)
    _ = _ := by ring

end ABCFormal.PaperOffset
