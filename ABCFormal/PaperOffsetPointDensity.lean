import ABCFormal.CapFullEndpoint

/-! Spatial tests and uniform bounds for the cap continuum density. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Set Filter MeasureTheory Complex Twilight CapWave Square
open scoped Topology ENNReal

private def factor (s b L a h : ℝ) (z : ℂ) :=
  capSpectrum s b L a h z / ((Real.pi:ℂ)*delta s b L z*(Real.sqrt (capNormSq a h):ℂ))

private theorem split_factor (s b L x a h : ℝ) (z : ℂ) :
    capPointFactor s b L x a h z = well s x z*factor s b L a h z := (mul_div_assoc ..)

private theorem factor_continuous {s b L a h E : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (hh : 0<h) (hN : 0<Real.sqrt (capNormSq a h)) (hE : 0≤E) :
    ContinuousAt (factor s b L a h) (E:ℂ) := by
  have hp : (h:ℂ)^2+(E:ℂ) ≠0 := by
    rw [←Complex.ofReal_pow,←Complex.ofReal_add]
    exact ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) hE).ne'
  exact (capSpectrum_analytic hL.le hp).continuousAt.div
    ((continuousAt_const.mul (delta_analytic s b L _).continuousAt).mul continuousAt_const)
    (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (delta_ne_real hs hb hL hE))
      (ofReal_ne_zero.mpr hN.ne'))

/-- The entire regular column has a continuous integral over every
measurable observation window contained in the well. -/
theorem cap_test_continuous {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (hh : 0<h) (hN : 0<Real.sqrt (capNormSq a h)) {S : Set ℝ} (sub : S ⊆ Ioc 0 1)
    {E : ℝ} (hE : 0≤E) :
    ContinuousAt (fun z : ℂ => ∫ x in S,capPointFactor s b L x a h z) (E:ℂ) := by
  have hm := continuous_parametric_integral_of_continuous (μ:=volume.restrict S)
    (f:=fun z x => well s x z) (well_joint s).1 (s:=Icc (0:ℝ) 1) isCompact_Icc
  rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_right.mpr (sub.trans Ioc_subset_Icc_self)] at hm
  simp_rw [split_factor,integral_mul_const]
  exact hm.continuousAt.mul (factor_continuous hs hb hL hh hN hE)

theorem cap_density_joint {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (hh : 0<h) (hN : 0<Real.sqrt (capNormSq a h)) :
    ContinuousOn (fun v : ℝ×ℝ => energySqrt (v.2:ℂ)*capPointFactor s b L v.1 a h v.2)
      (Icc 0 1 ×ˢ Ici 0) := by
  let w := fun v : ℝ×ℝ => well s v.1 (v.2:ℂ)
  have cw : Continuous w := Continuous.comp (g:=fun v : ℂ×ℝ => well s v.2 v.1)
    (f:=fun v : ℝ×ℝ => ((v.2:ℂ),v.1)) (well_joint s).1 ((continuous_ofReal.comp continuous_snd).prodMk continuous_fst)
  let d := fun v : ℝ×ℝ => (Real.sqrt v.2:ℂ)*(w v*factor s b L a h (v.2:ℂ))
  have cd : ContinuousOn d (Icc 0 1 ×ˢ Ici 0) := by
    intro v hv
    exact (((continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_snd)).continuousAt).mul
      (cw.continuousAt.mul ((factor_continuous (E:=v.2) hs hb hL hh hN hv.2).comp (f:=fun u : ℝ×ℝ => (u.2:ℂ)) (continuous_ofReal.comp continuous_snd).continuousAt))).continuousWithinAt
  apply cd.congr
  intro v hv
  have hE : 0≤v.2 := hv.2
  have e : energySqrt (v.2:ℂ)=(Real.sqrt v.2:ℂ) := by
    rw [energySqrt,Real.sqrt_eq_rpow,Complex.ofReal_cpow hE]
    push_cast; rfl
  simp only [d,w,e,split_factor]

theorem cap_density_high {s b L a h : ℝ} (hh : 0<h) (hN : 0<Real.sqrt (capNormSq a h))
    (disp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a) :
    ∃ R C : ℝ, 1≤R ∧ 0≤C ∧ ∀ x∈Icc (0:ℝ) 1, ∀ E : ℝ, R≤E →
      ‖energySqrt (E:ℂ)*capPointFactor s b L x a h E‖ ≤ C/E^2 := by
  obtain ⟨R,C,hR,hC,H⟩ := cap_high_uniform_of_identity (s:=s) (b:=b) (L:=L) 1 hh hN (capSpectrum_identity hh disp hm)
  exact ⟨R,C,hR,hC,fun x hx E he => (H x (by simpa only [abs_of_nonneg hx.1] using hx.2) E he (by simp)).2.1⟩

theorem cap_test_high {s b L a h : ℝ} (hh : 0<h) (hN : 0<Real.sqrt (capNormSq a h))
    (disp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a) {S : Set ℝ}
    (hS : MeasurableSet S) (sub : S ⊆ Ioc 0 1) :
    ∃ R C : ℝ, 1≤R ∧ 0≤C ∧ ∀ E : ℝ, R≤E →
      ‖energySqrt (E:ℂ)*(∫ x in S,capPointFactor s b L x a h E)‖ ≤ C/E^2 := by
  obtain ⟨R,C,hR,hC,H⟩ := cap_density_high (L:=L) hh hN disp hm
  have hf : volume S<⊤ := (measure_mono sub).trans_lt measure_Ioc_lt_top
  refine ⟨R,C*volume.real S,hR,mul_nonneg hC ENNReal.toReal_nonneg,fun E he => ?_⟩
  rw [←integral_const_mul]
  calc
    _ ≤ (C/E^2)*volume.real S := by
      apply norm_setIntegral_le_of_norm_le_const_ae hf
      filter_upwards [ae_restrict_mem (μ:=volume) hS] with x hx
      exact H x (Ioc_subset_Icc_self (sub hx)) E he
    _ = _ := by ring

end ABCFormal.PaperOffset
