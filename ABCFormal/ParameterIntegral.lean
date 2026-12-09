import ABCFormal.FourierEndpoint
import Mathlib.MeasureTheory.Integral.Prod

/-! Integration over a fixed spatial interval preserves holomorphy in momentum
when the wave function is jointly continuous and pointwise holomorphic. -/
noncomputable section
namespace ABCFormal
open Set Complex MeasureTheory Filter Metric
open scoped Topology Interval Real NNReal

private theorem interval_swap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : ℝ → ℝ → ℂ} (hc : Continuous f.uncurry) :
    (∫ x : ℝ in (0:ℝ)..a, ∫ y : ℝ in (0:ℝ)..b, f x y) =
      ∫ y : ℝ in (0:ℝ)..b, ∫ x : ℝ in (0:ℝ)..a, f x y := by
  simp_rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hb]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Cauchy's formula and Fubini applied to a finite spatial integral. -/
theorem analytic_parameter_integral {f : ℂ → ℝ → ℂ} {r : ℝ≥0} (hr : 0 < r) {L : ℝ} (hL : 0 ≤ L)
    (hc : Continuous (fun z : {p : ℂ // ‖p‖ < 2*(r:ℝ)} × ℝ => f z.1.1 z.2))
    (hd : ∀ x p, ‖p‖ < 2*(r:ℝ) → DifferentiableAt ℂ (fun q => f q x) p) :
    AnalyticAt ℂ (fun p => ∫ x : ℝ in (0:ℝ)..L, f p x) 0 := by
  let F := fun p : ℂ => ∫ x : ℝ in (0:ℝ)..L, f p x
  have hr' : (0:ℝ) < r := hr
  have hFC : ContinuousOn F {p : ℂ | ‖p‖ < 2*(r:ℝ)} :=
    continuousOn_iff_continuous_domRestrict.mpr
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 L)
  have hCircle (θ : ℝ) : ‖circleMap 0 r θ‖ < 2*(r:ℝ) := by
    simp only [norm_circleMap_zero,abs_of_pos hr']; linarith
  have hFCi : CircleIntegrable F 0 r := by
    apply ContinuousOn.circleIntegrable'
    apply hFC.mono
    intro z hz
    have h := mem_sphere_iff_norm.mp hz
    simp only [sub_zero,abs_of_pos hr'] at h
    change ‖z‖ < 2*(r:ℝ)
    linarith
  apply (hasFPowerSeriesOn_cauchy_integral hFCi hr).analyticAt.congr
  filter_upwards [ball_mem_nhds (0:ℂ) hr'] with w hw
  let k := fun θ : ℝ => deriv (circleMap 0 r) θ*(circleMap 0 r θ - w)⁻¹
  have hk : Continuous k := by
    simp only [k,deriv_circleMap]
    exact ((continuous_circleMap _ _).mul continuous_const).mul (continuous_circleMap_inv hw)
  let P := fun θ : ℝ => (⟨circleMap 0 r θ,hCircle θ⟩ : {p : ℂ // ‖p‖ < 2*(r:ℝ)})
  have hP : Continuous P := (continuous_circleMap _ _).subtype_mk _
  have hfull : Continuous (fun u : ℝ × ℝ => k u.1*f (circleMap 0 r u.1) u.2) :=
    (hk.comp continuous_fst).mul (hc.comp ((hP.comp continuous_fst).prodMk continuous_snd))
  have hswap := interval_swap (by positivity : 0 ≤ 2*Real.pi) hL
    (f:=fun θ x => k θ*f (circleMap 0 r θ) x) hfull
  have hi (x : ℝ) : (2*(Real.pi:ℂ)*I)⁻¹*(∫ θ : ℝ in (0:ℝ)..2*Real.pi,
      k θ*f (circleMap 0 r θ) x) = f w x := by
    have hdiff : DifferentiableOn ℂ (fun q => f q x) {p : ℂ | ‖p‖ < 2*(r:ℝ)} :=
      fun p hp => (hd x p hp).differentiableWithinAt
    have hcl : closure (ball (0:ℂ) r) ⊆ {p : ℂ | ‖p‖ < 2*(r:ℝ)} := by
      intro z hz
      have hz' : ‖z‖ ≤ r := by simpa [mem_closedBall] using closure_ball_subset_closedBall hz
      change ‖z‖ < 2*(r:ℝ)
      linarith
    have hC := (hdiff.mono hcl).diffContOnCl
    simpa [circleIntegral,k,smul_eq_mul,mul_assoc] using hC.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  change (2*(Real.pi:ℂ)*I)⁻¹*(∫ θ : ℝ in (0:ℝ)..2*Real.pi,
    deriv (circleMap 0 r) θ*((circleMap 0 r θ-w)⁻¹*F (circleMap 0 r θ))) = F w
  have hθ (θ : ℝ) : deriv (circleMap 0 r) θ*((circleMap 0 r θ-w)⁻¹*F (circleMap 0 r θ)) =
      ∫ x : ℝ in (0:ℝ)..L, k θ*f (circleMap 0 r θ) x := by
    rw [intervalIntegral.integral_const_mul]
    simp [k,F,mul_assoc]
  simp_rw [hθ]
  rw [hswap, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun x _ => hi x)

end ABCFormal
