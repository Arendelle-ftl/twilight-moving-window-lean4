import ABCFormal.PaperPoschlSurvivalResolvent
import ABCFormal.PoschlPhysicalObservables
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Meromorphic continuation of the projected operator resolvent through
the continuous spectrum on the regular momentum strip. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Complex MeasureTheory Set Filter Twilight Metric
open scoped Topology

/-- Holomorphy after integration against one common integrable majorant.
The secant at the differentiated point is bounded on a circle and hence
inside the disk by the maximum-modulus principle. -/
private theorem analytic_parametric_dominated {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → ℂ} {U : Set ℂ} (hU : IsOpen U) {w : X → ℝ}
    (hi : Integrable w μ) (hfm : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (ha : ∀ᵐ x ∂μ, ∀ z ∈ U, AnalyticAt ℂ (fun k => F k x) z)
    (hb : ∀ᵐ x ∂μ, ∀ z ∈ U, ‖F z x‖ ≤ w x) :
    AnalyticOnNhd ℂ (fun k => ∫ x, F k x ∂μ) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro p hp
  obtain ⟨r, hr, hcl⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  have hiF (k : ℂ) (hk : k ∈ U) := hi.mono' (hfm k hk) (hb.mono fun _ h => h k hk)
  let D := fun (k : ℂ) (x : X) => slope (fun z => F z x) p k
  let d := fun x : X => deriv (fun z => F z x) p
  let M := fun x => (2/r)*w x
  have hd : ∀ᵐ x ∂μ, Tendsto (fun k => D k x) (𝓝[≠] p) (𝓝 (d x)) :=
    ha.mono fun x hx => hasDerivAt_iff_tendsto_slope.mp (hx p hp).differentiableAt.hasDerivAt
  have hm : ∀ᶠ k in 𝓝[≠] p, AEStronglyMeasurable (D k) μ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hp)] with k hk
    simpa only [D,slope_def_field,div_eq_mul_inv,Pi.mul_def,Pi.sub_apply] using
      ((hfm k hk).sub (hfm p hp)).mul (aestronglyMeasurable_const (b:=(k-p)⁻¹))
  have hmajor : ∀ᶠ k in 𝓝[≠] p, ∀ᵐ x ∂μ, ‖D k x‖ ≤ M x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr), self_mem_nhdsWithin] with k hk hkp
    filter_upwards [ha,hb] with x hax hbx
    let f := fun z => F z x
    have hdf : DifferentiableOn ℂ f U := fun z hz => (hax z hz).differentiableAt.differentiableWithinAt
    have hds := (Complex.differentiableOn_dslope (hU.mem_nhds hp)).2 hdf
    change k ≠ p at hkp
    change ‖slope f p k‖ ≤ _
    rw [←dslope_of_ne f hkp]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball p r) isBounded_ball
      (hds.diffContOnCl_ball hcl)
    · intro z hz
      rw [frontier_ball p hr.ne'] at hz
      have hn : ‖z-p‖=r := mem_sphere_iff_norm.mp hz
      have hnz : z ≠ p := by rintro rfl; simp at hn; linarith
      rw [dslope_of_ne _ hnz,slope_def_field,norm_div,hn]
      apply (div_le_iff₀ hr).2
      have hl := (norm_sub_le (f z) (f p)).trans (add_le_add (hbx z (hcl (sphere_subset_closedBall hz))) (hbx p hp))
      dsimp only [M]
      field_simp [hr.ne']
      linarith
    · exact subset_closure hk
  have ht := tendsto_integral_filter_of_dominated_convergence M hm hmajor (hi.const_mul _) hd
  have H : HasDerivAt (fun z => ∫ x, F z x ∂μ) (∫ x, d x ∂μ) p := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply ht.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hp)] with k hk
    simp [D,slope_def_field,integral_div,integral_sub (hiF k hk) (hiF p hp)]
  exact H.differentiableAt.differentiableWithinAt

private def projectedNumerator (g B : ℝ) (ψ : ℝ → ℝ) (k : ℂ) (z : ℝ × ℝ) : ℂ :=
  (ψ z.1:ℂ) * ((jostTransfer g B).s (k^2) (min z.1 z.2) *
    rightJost g B k (max z.1 z.2)) * (ψ z.2:ℂ)

theorem projected_numerator_analytic {g : ℝ} (hg : 0 ≤ g) (B : ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hi : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0)) :
    AnalyticOnNhd ℂ (fun k => ∫ z, projectedNumerator g B ψ k z ∂halfLineMeasure.prod halfLineMeasure)
      {p : ℂ | |p.im| < 1/2} := by
  obtain ⟨R,hR,hr⟩ := regular_strip_bound hg B
  obtain ⟨K,hK,hk⟩ := full_profile_bound hg B
  let U := {p : ℂ | |p.im| < 1/2}
  have hU : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
  let μ := halfLineMeasure.prod halfLineMeasure
  have quad : ∀ᵐ z : ℝ×ℝ ∂μ, 0 < z.1 ∧ 0 < z.2 := by
    exact ae_positive_quadrant
  apply analytic_parametric_dominated hU ((hi.mul_prod hi).const_mul (R*K))
  · intro k h
    have cS := (jostTransfer g B).joint.comp
      ((continuous_const (y:=k^2)).prodMk (continuous_fst.min continuous_snd))
    have cJ : Continuous (rightJost g B k) := continuous_iff_continuousAt.mpr fun x =>
      (gauss_schrodinger_halfPlane hg B x (by linarith [(abs_lt.mp (show |k.im|<1/2 from h)).1])).1.continuousAt
    have cw := Complex.continuous_ofReal.comp hψ
    exact ((cw.comp continuous_fst).mul (cS.mul (cJ.comp (continuous_fst.max continuous_snd)))
      |>.mul (cw.comp continuous_snd)).aestronglyMeasurable
  · filter_upwards [quad] with z hz k hs
    have aS := ((jostTransfer g B).analytic (k^2) (min z.1 z.2) (le_min hz.1.le hz.2.le)).1.comp
      (f:=fun k : ℂ => k^2) (analyticAt_id.pow 2)
    have aJ := rightJost_analytic_halfPlane hg B (max z.1 z.2) (by linarith [(abs_lt.mp (show |k.im|<1/2 from hs)).1])
    exact (analyticAt_const.mul (aS.mul aJ)).mul analyticAt_const
  · filter_upwards [quad] with z hz k hs
    have h₁ := hr k hs _ (le_min hz.1.le hz.2.le)
    have h₂ := hk k (abs_lt.mp hs).1.le (max z.1 z.2) (hz.1.le.trans (le_max_left z.1 z.2))
    have H := mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hR (Real.exp_pos _).le)
    simp only [projectedNumerator,norm_mul,Complex.norm_real]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (norm_nonneg _)) (norm_nonneg _)).trans_eq
    have he : Real.exp (min z.1 z.2)*Real.exp (max z.1 z.2) = Real.exp z.1*Real.exp z.2 := by
      rw [←Real.exp_add,←Real.exp_add,min_add_max]
    linear_combination (R*K*‖ψ z.1‖*‖ψ z.2‖)*he

/-- The full scalar kernel is meromorphic in the strip, including its
continuation from physical momenta to the outgoing first resonance. -/
theorem projected_meromorphic {g : ℝ} (hg : 0 ≤ g) (B : ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hi : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0)) :
    MeromorphicOn (projectedResolvent g B ψ) {p : ℂ | |p.im| < 1/2} := by
  intro p hp
  have hN := (projected_numerator_analytic hg B hψ hi p hp).meromorphicAt
  have hF := (rightJost_analytic_halfPlane hg B 0 (by linarith [(abs_lt.mp (show |p.im|<1/2 from hp)).1])).meromorphicAt
  apply (hN.div hF).congr
  apply Eventually.of_forall
  intro k
  change (∫ z, projectedNumerator g B ψ k z ∂halfLineMeasure.prod halfLineMeasure) /
    rightJost g B k 0 = _
  rw [←integral_div]
  unfold projectedResolvent
  apply integral_congr_ae
  filter_upwards with z
  dsimp [projectedNumerator,canonicalGreen]
  ring

/-- The residue in the meromorphically continued physical scalar pairing
uses the entire normalized capped state on both spatial variables. -/
theorem projected_capped_residue {q c E eig : ℝ} {ψ dψ : ℝ → ℝ}
    (hq : max 6 (E+6) ≤ q) (hB : 0 ≤ Real.log (c*q))
    (h : CappedPreparation q (Real.log (c*q)) eig E ψ dψ)
    {p : ℂ} (hp : ‖p‖<1/2) (hp0 : p ≠ 0)
    (hz : rightJost (q^2) (Real.log (c*q)) p 0=0) (hd : deriv (wallValue q c) p ≠ 0) :
    Tendsto (fun k : ℂ => (p^2-k^2)*projectedResolvent (q^2) (Real.log (c*q)) ψ k) (𝓝[≠] p)
      (𝓝 (survivalPole q c p ψ)) := by
  apply (capped_resolvent_residue hq hB h hp hp0 hz hd).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_id.eventually_ne hp0),
    mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt.eventually_lt_const hp)] with k hk hn
  rw [projected_eq_survival _ _ _ ((Complex.abs_im_le_norm k).trans_lt hn) hk]

end ABCFormal.PoschlSeries
