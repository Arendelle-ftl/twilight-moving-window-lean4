import ABCFormal.ProfileStrongResult
import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute joint integrability on the finite well and the full continuum.
This is the Fubini justification needed for spatial tests of the spectral formula. -/
noncomputable section
namespace ABCFormal.MovingEvolution
open MeasureTheory Set Filter Complex ProfileEndpoint ProfileTransfer ProfileBasis ProfileDetector ProfileModel
open scoped Topology

theorem source_joint_integrable {V : ℝ → ℝ} (f g : Column V) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (hV : FiniteProfile V) (h0 : jost f g a d 0 ≠ 0) {J : ℂ → ℂ}
    (han : ∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ J z)
    (hh : ∃ P B : ℝ, 0≤B ∧ ∀ p : ℂ, P≤‖p‖ → |p.im|≤1 → ‖p‖^3*‖J (p^2)‖≤B) :
    Integrable (fun u : ℝ × ℝ =>
      rootEnergy (u.2 : ℂ) * sourceDensity f g a d u.1 J (u.2 : ℂ))
      ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let ρ := fun u : ℝ × ℝ => rootEnergy (u.2 : ℂ) * sourceDensity f g a d u.1 J (u.2 : ℂ)
  let D := Icc 0 a ×ˢ Ici (0 : ℝ)
  have cv : Continuous (fun u : ℝ × ℝ => (u.2 : ℂ)) := Complex.continuous_ofReal.comp continuous_snd
  have hc : ContinuousOn ρ D := by
    intro u hu
    have hu' : 0 ≤ (u.2 : ℂ).re := hu.2
    have w := (CapWave.well_joint 0).1.comp (cv.prodMk continuous_fst)
    have j := (han _ hu').continuousAt.comp (f:=fun v:ℝ×ℝ => (v.2:ℂ)) (cv.continuousAt (x := u))
    have δ := (delta_analytic f g a d (u.2 : ℂ)).continuousAt.comp (f:=fun v:ℝ×ℝ => (v.2:ℂ)) (cv.continuousAt (x := u))
    exact (((rootEnergy_regular hu').comp (f:=fun v:ℝ×ℝ => (v.2:ℂ)) cv.continuousAt).mul
      ((w.continuousAt.mul j).div (continuousAt_const.mul δ)
        (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (real_axis_nonzero f g hd hf hg h0 hu.2)))).continuousWithinAt
  obtain ⟨R,C,hR,hC,hHigh⟩ := source_uniform_high f g ha hd hf hg hV a hh
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=R))).exists_bound_of_continuousOn
    (hc.mono (fun u hu => ⟨hu.1,hu.2.1⟩) : ContinuousOn ρ (Icc 0 a ×ˢ Icc 0 R))
  let b := fun E : ℝ => if E ≤ R then M else C * E ^ (-(3/2:ℝ))
  have hRp := zero_lt_one.trans_le hR
  have hi : IntegrableOn b (Ioi (0:ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hRp.le, integrableOn_union]
    constructor
    · exact ((intervalIntegrable_const (μ:=volume) (a:=(0:ℝ)) (b:=R) (c:=M)).1).congr_fun
        (fun E hE => by simp [b,hE.2]) measurableSet_Ioc
    · apply ((integrableOn_Ioi_rpow_of_lt (a:= -(3/2:ℝ)) (by norm_num) hRp).const_mul C).congr
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi R) measurableSet_Ioi] with E hE
      simp [b,not_le.mpr (show R < E from hE)]
  have hb := (integrable_const (μ := volume.restrict (Ioc 0 a)) (c := (1:ℝ))).mul_prod hi
  simp only [one_mul] at hb
  apply hb.mono'
  · rw [Measure.prod_restrict]
    exact (hc.mono (fun u hu => ⟨⟨hu.1.1.le,hu.1.2⟩,(show 0 < u.2 from hu.2).le⟩) :
      ContinuousOn ρ (Ioc 0 a ×ˢ Ioi 0)).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (μ:=volume.prod volume) (measurableSet_Ioc.prod measurableSet_Ioi)]
      with u hu
    obtain ⟨x,E⟩ := u
    have hx : x ∈ Icc 0 a := ⟨hu.1.1.le,hu.1.2⟩
    have hp : 0 < E := hu.2
    by_cases hE : E ≤ R
    · simpa [ρ,b,hE] using hM (x,E) ⟨hx,⟨hp.le,hE⟩⟩
    · have hh' := (hHigh (E:ℂ) (le_of_not_ge hE) (by simp)).2 x (by simpa [abs_of_nonneg hx.1] using hx.2)
      have he : Real.sqrt E ^ 3 = E^(3/2:ℝ) := by
        rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hp.le]; congr 1; norm_num
      change ‖ρ (x,E)‖ ≤ b E
      rw [show b E = C / E^(3/2:ℝ) by simp [b,hE,Real.rpow_neg hp.le,div_eq_mul_inv]]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr (by simpa only [ρ, Complex.ofReal_re,he] using hh')

theorem boxed_density_joint (B : Barrier) (q : ℝ) :
    Integrable (fun u : ℝ × ℝ => rootEnergy (u.2 : ℂ) * B.multiplier q u.1 (u.2 : ℂ))
      ((volume.restrict (Ioc 0 B.a)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have h0 : B.jost q 0 ≠ 0 := by rw [B.jost_zero]; exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  exact source_joint_integrable (neumann B.finite q) (dirichlet B.finite q) B.well_pos.le B.width_pos.le
    (neumann_initial B.finite q) (dirichlet_initial B.finite q) (B.finite.scale (q^2)) h0
    (fun z _ => ProfileEndpoint.projection_analytic B.well_pos.le z) B.boxed_energy_high

theorem cap_density_joint (B : Barrier) {e h : ℝ→ℝ} {q : ℝ} (hh : 0<h q)
    (hr : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0) :
    Integrable (fun u : ℝ × ℝ => rootEnergy (u.2 : ℂ) * B.capMultiplier e h q u.1 (u.2 : ℂ))
      ((volume.restrict (Ioc 0 B.a)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have h0 : B.jost q 0 ≠ 0 := by rw [B.jost_zero]; exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  obtain ⟨ha,hHigh⟩ := B.cap_energy_inputs hh hr
  exact source_joint_integrable (neumann B.finite q) (dirichlet B.finite q) B.well_pos.le B.width_pos.le
    (neumann_initial B.finite q) (dirichlet_initial B.finite q) (B.finite.scale (q^2)) h0 ha hHigh

end ABCFormal.MovingEvolution
