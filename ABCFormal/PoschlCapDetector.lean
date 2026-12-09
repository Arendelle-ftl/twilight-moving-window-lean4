import ABCFormal.PoschlCapEndpoint
import ABCFormal.WindowDetector

/-! The finite-width well detector sees the actual real-energy Fourier
window of the full capped state. Its scaled spatial L² norm converges to
the threshold norm used in the height-action limit. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Metric Complex MeasureTheory
open ABCFormal.PoschlTeller
open scoped Topology Interval

set_option maxHeartbeats 350000 in
private theorem common_energy_germ {g : ℝ} (hg : 0<g) (B : ℝ) {ψ : ℝ→ℝ}
    (hO : AnalyticAt ℂ (fullRegularOverlap g B ψ) 0) :
    ∃ ε : ℝ, 0<ε ∧ ∀ L : ℝ, 0<L → L≤ε →
      let A := fun x : ℝ => fullSourceDensity g B ψ x ∘ rootEnergy
      ContinuousOn (fun z : ℝ × ℂ => A z.1 z.2) (univ ×ˢ (Icc (0:ℝ) L ×ℂ Icc (-L) 0)) ∧
      ∀ x, DifferentiableOn ℂ (A x) (Ioo (0:ℝ) L ×ℂ Ioo (-L) 0) := by
  let T := fun p : ℂ => fullRegularOverlap g B ψ p /
    (wronskian g B p*((Real.pi:ℂ)*rightJost g B p 0*rightJost g B (-p) 0))
  have hJ := rightJost_analytic_momentum hg.le B 0
  have hJ' : AnalyticAt ℂ (fun p : ℂ => rightJost g B (-p) 0) 0 := by
    simpa only [Function.comp_def] using
      (by simpa using hJ : AnalyticAt ℂ (fun p => rightJost g B p 0) (-(0:ℂ))).comp
        (f := fun p : ℂ => -p) analyticAt_id.neg
  have hT : AnalyticAt ℂ T 0 := hO.div
    ((wronskian_analytic_momentum hg B).mul ((analyticAt_const.mul hJ).mul hJ'))
    (by simp [wronskian_zero_ne hg,rightJost_zero_ne hg.le,Real.pi_ne_zero])
  have he (x : ℝ) (p : ℂ) : fullSourceDensity g B ψ x p=dirichletNumerator g B p x*T p := by
    rw [fullSourceDensity_eq];simp [T,regularValue,div_eq_mul_inv,mul_inv_rev];ring
  have hroot : Tendsto rootEnergy (𝓝 0) (𝓝 0) := by
    simpa [rootEnergy] using (rootEnergy_regular (by norm_num : 0≤(0:ℂ).re)).tendsto
  have hsmall : ∀ᶠ k : ℂ in 𝓝 0, ‖k‖<1/2 := by
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : 0<(1/2:ℝ))] with p hp
    simpa only [Metric.mem_ball,dist_zero_right] using hp
  have hevent : {z : ℂ | AnalyticAt ℂ T (rootEnergy z) ∧ ‖rootEnergy z‖<1/2}∈𝓝 (0:ℂ) :=
    hroot.eventually (hT.eventually_analyticAt.and hsmall)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨r/4,by positivity,?_⟩
  intro L hL hLr
  let D := Icc (0:ℝ) L ×ℂ Icc (-L) 0
  have hrz {z : ℂ} (hz : z∈D) : AnalyticAt ℂ T (rootEnergy z) ∧ ‖rootEnergy z‖<1/2 := by
    apply hball
    rw [mem_ball,dist_zero_right]
    have hh := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz.1.1,abs_of_nonpos hz.2.2] at hh
    linarith [hz.1.2,hz.2.1]
  have hrc : ContinuousOn rootEnergy D := fun _ hz => (rootEnergy_regular hz.1.1).continuousWithinAt
  let S := univ (α:=ℝ) ×ˢ D
  have hτ : Continuous (fun a : S => rootEnergy a.1.2) := hrc.comp_continuous
    (continuous_snd.comp continuous_subtype_val) (fun a => a.2.2)
  let m := fun a : S => (⟨rootEnergy a.1.2,(hrz (z:=a.1.2) a.2.2).2⟩:MomDisk)
  have hm : Continuous m := hτ.subtype_mk _
  have hx : Continuous (fun a : S => a.1.1) := continuous_fst.comp continuous_subtype_val
  have hN := (numerator_joint hg.le B).comp (hm.prodMk hx)
  constructor
  · apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun a : S => fullSourceDensity g B ψ a.1.1 (rootEnergy a.1.2))
    simp_rw [he]
    have hTC : Continuous (fun a : S => T (rootEnergy a.1.2)) :=
      continuous_iff_continuousAt.mpr (fun a : S => (hrz (z:=a.1.2) a.2.2).1.continuousAt.comp
        (f:=fun a : S => rootEnergy a.1.2) (x:=a) (hτ.continuousAt (x:=a)))
    exact hN.mul hTC
  intro x z hz
  have hz' : z∈D := ⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2.1.le,hz.2.2.le⟩
  have h := hrz hz'
  let p := rootEnergy z
  have hn : AnalyticAt ℂ (fun k : ℂ => dirichletNumerator g B k x) p :=
    ((rightJost_analytic_at hg.le B 0 h.2).mul (rightJost_analytic_at hg.le B (2*B-x) h.2)).sub
      ((rightJost_analytic_at hg.le B (2*B) h.2).mul (rightJost_analytic_at hg.le B x h.2))
  have hdiff : DifferentiableAt ℂ rootEnergy z :=
    differentiableAt_id.cpow_const (c:=(1/2:ℂ)) (Or.inl hz.1.1)
  simpa only [Function.comp_def,Pi.mul_apply,he] using ((hn.mul h.1).differentiableAt.comp z hdiff).differentiableWithinAt

theorem capped_cut_norm_lead (q B R : ℝ) (ψ : ℝ→ℝ) :
    Real.sqrt (∫ x in (0:ℝ)..R, ‖fourierLead (fullSourceDensity (q^2) B ψ x 0)‖^2) =
      cappedCutNorm q B R ψ := by
  let f := fun x : ℝ => ∫ y in Ioi (0:ℝ), densityFactor (q^2) B x y 0*(ψ y:ℂ)
  have he (x : ℝ) : fullSourceDensity (q^2) B ψ x 0=f x/(Real.pi:ℂ) := by
    simp only [fullSourceDensity,div_eq_mul_inv,integral_mul_const,f]
  have hK : 0 ≤ innerCutConstant := by dsimp [innerCutConstant];positivity
  have hn (x : ℝ) : ‖fourierLead (fullSourceDensity (q^2) B ψ x 0)‖ = innerCutConstant*‖f x‖ := by
    rw [fourierLead_phase,he,norm_mul,Complex.norm_exp,norm_smul,norm_div (f x) (Real.pi:ℂ),Complex.norm_of_nonneg Real.pi_pos.le,
      Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤Real.sqrt Real.pi/2)]
    have hphase : (-(3*(Real.pi:ℂ)/4)*I).re = 0 := by simp [Complex.mul_re]
    rw [hphase,Real.exp_zero,one_mul];dsimp [innerCutConstant];ring
  simp only [hn,mul_pow,intervalIntegral.integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hK]
  rfl

/-- Every fixed finite detector, including the allowed well and the crest
window at this height, has the indicated nonzero norm coefficient. -/
theorem capped_detector_fourier_endpoint {q c eig E R : ℝ} {ψ dψ : ℝ→ℝ}
    (hc : 0<c) (hq : max 6 (E+6)≤q) (hB : preparationRadius c E≤Real.log (c*q))
    (h : CappedPreparation q (Real.log (c*q)) eig E ψ dψ) (hR : 0<R) :
    let B := Real.log (c*q)
    0<cappedCutNorm q B R ψ ∧ ∃ ε : ℝ, 0<ε ∧ ∀ L : ℝ, 0<L → L≤ε →
      Tendsto (fun t : ℝ => t^(3/2:ℝ)*Real.sqrt (∫ x in (0:ℝ)..R,
        ‖windowFourier (fullSourceDensity (q^2) B ψ x ∘ rootEnergy) L t‖^2))
        atTop (𝓝 (cappedCutNorm q B R ψ)) := by
  let B := Real.log (c*q)
  have hq' : max 4 (E+4)≤q := by apply max_le <;> linarith [le_max_left 6 (E+6),le_max_right 6 (E+6)]
  have hq₀ : 0<q := by linarith [(le_max_left _ _).trans hq']
  have hE := h.eigen_pos.le.trans h.eigen_le
  have hb : 0≤B := (show 0≤preparationRadius c E from zero_le_one.trans (le_max_left ..)).trans hB
  have ho : 0<capOverlap q B ψ := lt_of_lt_of_le (by positivity) (capped_overlap_bounds hc hq' hB h).2.1
  obtain ⟨K,hK,hdec⟩ := capped_exp4_bound hb hq h
  obtain ⟨ε,hε,hprop⟩ := common_energy_germ (sq_pos_of_pos hq₀) B
    (fullRegularOverlap_analytic (sq_pos_of_pos hq₀) B h.cont hK hdec)
  refine ⟨?_,ε,hε,?_⟩
  · rw [cappedCutNorm_factor]
    have hJ := realProfile_pos (sq_nonneg q) B
    exact mul_pos (mul_pos (by dsimp [innerCutConstant];positivity)
      (abs_pos.mpr (div_ne_zero ho.ne' (pow_ne_zero _ hJ.ne')))) (windowNorm_pos hq₀ hR)
  intro L hL hLε
  obtain ⟨hcont,holo⟩ := hprop L hL hLε
  have hh := detector_window_fourier hL hR.le hcont holo
  have hroot : rootEnergy 0=0 := by simp [rootEnergy]
  simp only [Function.comp_apply,hroot,capped_cut_norm_lead] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have he : 0≤t^(3/2:ℝ) := Real.rpow_nonneg ht _
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg he,mul_pow,intervalIntegral.integral_const_mul,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq he]
  rfl

end ABCFormal.PoschlSeries
