import ABCFormal.CapFullEndpoint

/-! The physically normalized full capped state in both slots of the
square-barrier survival amplitude, including the exterior below the well
floor. The same pole and threshold coefficients are used in the balance. -/
noncomputable section
namespace ABCFormal.CapWave
open Set Filter Twilight ABCFormal.OffsetBranch
open scoped Topology

/-- Numerator of the scalar tail after extracting the squared zero-energy
Jost slope. The expression reuses the full half-line source integral measured
at x=1; its regular-wave factor h(s,1) cancels. -/
def capScalarNumerator (s L b : ℝ) : ℝ :=
  (capNumerator s L 1 b)^2 /
    ((Real.sqrt Real.pi/2/Real.pi)*(Square.h s 1)^2)

theorem cap_scalar_threshold {s L b a K : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (ha : a=capA s b) (hk : K=capK s b) (hK : 0<K) (hn : 0<Real.sqrt (capNormSq a K)) :
    ‖fourierLead (capSurvivalFactor s b L a K 0)‖ =
      Square.tail s b L (capScalarNumerator s L b) := by
  subst a K
  have hf : ‖Complex.exp (-(3*(Real.pi:ℂ)/4)*Complex.I)‖=1 := by
    rw [Complex.norm_exp];simp [Complex.mul_re]
  have hsp := Square.slope_pos hs hb hL
  have hh := Square.h_pos hs (by norm_num : (0:ℝ)<1)
  have hπ := Real.sqrt_pos.mpr Real.pi_pos
  rw [fourierLead_phase,norm_mul,hf,one_mul,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt Real.pi/2),
      capSurvivalFactor,capSpectrum_zero hb.ne' hK,Square.delta_zero hb.ne']
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,abs_of_pos Real.pi_pos]
  unfold Square.tail capScalarNumerator capNumerator
  field_simp [hπ.ne',Real.pi_ne_zero,hn.ne',hsp.ne',hh.ne']

/-- Scalar survival on any first outgoing branch with the physically
matched wave numbers. The pole and the genuine Fourier coefficient both
come from a normalized full capped state. -/
theorem capped_scalar_envelope_of_matching {s L : ℝ} {k p : ℝ→ℂ}
    (hs : 0≤s) (hL : 0<L) (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ)))
    (hp : Tendsto p atTop (𝓝 ((Real.sqrt (Real.pi^2+s^2):ℝ):ℂ)))
    (hdisp : ∀ᶠ b in atTop, p b^2=k b^2+(s:ℂ)^2)
    (hz : ∀ᶠ b in atTop, ABCFormal.OffsetPole.denominator (k b) (p b) (Twilight.rightBarrierRoot b (p b)) L=0) :
    Tendsto (fun b : ℝ => Action.lateRoot (Action.balanceData ‖cappedResidue s L b (k b)‖
      ‖fourierLead (capSurvivalFactor s b L (capA s b) (capK s b) 0)‖ (outgoingEnergyWidth (k b)))/(b*L))
      atTop (𝓝 10) := by
  let H := (Real.sqrt Real.pi/2/Real.pi)*(Square.h s 1)^2
  let n := (Real.sqrt Real.pi/2)*Square.h s 1*(Real.pi*Square.h s 1/(Real.pi^2+s^2))/
    (Real.pi*Real.sqrt (1/2:ℝ))
  have hh := Square.h_pos hs (by norm_num : (0:ℝ)<1)
  have hn : 0<n := by dsimp [n];positivity
  have hH : 0<H := by dsimp [H];positivity
  have hN : Tendsto (capScalarNumerator s L) atTop (𝓝 (n^2/H)) :=
    ((capNumerator_limit hL s 1).pow 2).div_const H
  have hN' : 0<n^2/H := div_pos (sq_pos_of_pos hn) hH
  have hres : Tendsto (fun b : ℝ => ‖cappedResidue s L b (k b)‖) atTop (𝓝 1) := by
    simpa using (capped_residue_limit (s:=s) hL hk).norm
  have hrat := hres.div hN hN'.ne'
  have ht := OffsetPole.first_twilight_of_matching hs hL (by norm_num : 0<(1:ℝ)) (div_pos one_pos hN')
    (by positivity : 0<Real.sqrt (Real.pi^2+s^2)) hrat hk hp hdisp hz
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(cap_parameters_limit s).2.eventually_gt_atTop 0,
    (capNormSq_limit s).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with b hb hK hnorm
  rw [cap_scalar_threshold hs hb hL rfl rfl hK (Real.sqrt_pos.mpr hnorm)]
  dsimp only [Pi.div_apply,Action.balanceData,Square.tail]
  ring_nf

theorem capped_scalar_envelope_ten {s L : ℝ} (hs : 0≤s) (hL : 0<L) :
    ∃ k : ℝ→ℂ, Tendsto k atTop (𝓝 (Real.pi:ℂ)) ∧
      Tendsto (fun b : ℝ => Action.lateRoot (Action.balanceData ‖cappedResidue s L b (k b)‖
        ‖fourierLead (capSurvivalFactor s b L (capA s b) (capK s b) 0)‖ (outgoingEnergyWidth (k b)))/(b*L))
        atTop (𝓝 10) := by
  obtain ⟨k,p,hk,hp,hdisp,_,_,hz⟩ := exists_physical_offset_ground s L hL
  exact ⟨k,hk,capped_scalar_envelope_of_matching hs hL hk hp (Eventually.of_forall hdisp) hz⟩

end ABCFormal.CapWave
