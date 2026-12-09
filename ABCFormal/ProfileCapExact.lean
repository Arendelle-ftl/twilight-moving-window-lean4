import ABCFormal.ProfileCapStrength
import ABCFormal.ProfileCommon

/-! The explicit source-independent ratio in the two ground preparations
for an observation on the entire free well of length a. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Complex Filter Set MeasureTheory ProfileBox ProfilePoleCap
open scoped Topology Interval

variable (B : ProfileModel.Barrier)

theorem tail_width_constant_formula :
    B.tailWidthConstant=B.a^5/(4*Real.sqrt (6*Real.pi)*Real.pi^4) := by
  have ha := B.well_pos
  have hp := Real.pi_pos
  have hf := freq_pos ha
  have hs := scale_pos ha
  have hz : size B.a 0^2=B.a^3/3 := by
    simp only [size,mode_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have I : (∫ x : ℝ in (0:ℝ)..B.a, x^2)=B.a^3/3 := by norm_num [integral_pow]
    rw [I,Real.sq_sqrt (by positivity)]
  have h0 := B.tailWidthConstant_pos
  have h1 : 0<B.a^5/(4*Real.sqrt (6*Real.pi)*Real.pi^4) := by positivity
  apply (sq_eq_sq₀ h0.le h1.le).mp
  dsimp only [tailWidthConstant,endpointWeight,scale,freq]
  simp only [div_pow,mul_pow, hz,Real.sq_sqrt hp.le,Real.sq_sqrt (by positivity : 0≤2/B.a),
    Real.sq_sqrt (by positivity : 0≤6*Real.pi)]
  field_simp [ha.ne',hp.ne']; ring

/-- Both normalized preparations have a unit limiting ground-pole
coefficient and identical threshold-to-width ratios. -/
theorem matched_prefactors {vc : ℝ} (hvc : 0<vc) {P : ℝ→ℂ} {k : ℝ→ℝ}
    (hP : B.GroundPole P) (hk : B.CappedGround vc k) :
    ∀ J∈({B.boxedSource,B.groundSource vc k}:Set (ℝ→ℂ→ℂ)),
      Tendsto (B.poleNorm P J) atTop (𝓝 1) ∧
      Tendsto (fun q => B.tailNorm J q/Gamma P q) atTop
        (𝓝 (B.a^5/(4*Real.sqrt (6*Real.pi)*Real.pi^4))) := by
  obtain ⟨h0,hp,h1,h2⟩ := B.capped_prefactors hvc hP hk
  rw [B.tail_width_constant_formula] at h2
  intro J hJ
  rcases hJ with rfl|hJ
  · have ha := B.well_pos
    have hs := scale_pos ha
    have hJp := ((continuous_overlap B.a).continuousAt.tendsto.comp hP.near).norm
    rw [overlap_at_frequency ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hs)] at hJp
    have hm := (B.pole_weight_limit hP).mul hJp
    have h₁ : Tendsto (B.poleNorm P B.boxedSource) atTop (𝓝 1) := by
      change Tendsto (fun q => B.poleWeight P q * ‖overlap B.a (P q)‖) atTop (𝓝 1)
      simpa [hs.ne'] using! hm
    refine ⟨h₁,?_⟩
    have he := boxed_first_moment ha
    have δ : 0 < 2/scale B.a := div_pos (by norm_num) hs
    have hc : Tendsto (fun q => ‖B.boxedSource q 0‖/‖B.groundSource vc k q 0‖) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x:=2/scale B.a)).div h0 δ.ne'
      rw [div_self δ.ne'] at h
      simpa only [Pi.div_def,boxedSource,he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos δ,groundSource] using h
    have H := hc.mul h2
    rw [one_mul] at H
    apply H.congr'
    filter_upwards [h0.eventually_ne δ.ne'] with q hq
    change (‖B.boxedSource q 0‖/‖B.groundSource vc k q 0‖)*
      (B.endpointWeight*‖B.groundSource vc k q 0‖/B.Fzero q^2/Gamma P q) = _
    have hn : ‖B.groundSource vc k q 0‖≠0 := hq
    unfold tailNorm
    rw [div_eq_mul_inv (‖B.boxedSource q 0‖)]
    simp only [div_eq_mul_inv]
    calc
      _ = (‖B.groundSource vc k q 0‖*(‖B.groundSource vc k q 0‖)⁻¹) *
        (B.endpointWeight*‖B.boxedSource q 0‖*(B.Fzero q^2)⁻¹*(Gamma P q)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn,one_mul]
  · rw [mem_singleton_iff.mp hJ]
    exact ⟨h1,h2⟩

end ABCFormal.ProfileModel.Barrier
