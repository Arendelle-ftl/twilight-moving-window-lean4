import ABCFormal.StripFourier
import TwilightExtensions.BoundaryCauchyRectangle

/-! Deformation of the full positive-energy Fourier ray through one pole. The
strip may vary between applications. Boundary regularity permits the square
root at the threshold. No equality or estimate for a time remainder is an input. -/
noncomputable section
namespace ABCFormal.MovingContour
open Set Filter MeasureTheory Complex
open scoped Topology Interval

def pt (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
@[simp] theorem re_pt (x y : ℝ) : (pt x y).re = x := by simp [pt]
@[simp] theorem im_pt (x y : ℝ) : (pt x y).im = y := by simp [pt]

def integrand (ρ : ℂ → ℂ) (t x y : ℝ) : ℂ := exp (-I * pt x y * t) * ρ (pt x y)

theorem norm_integrand (ρ : ℂ → ℂ) (t x y : ℝ) :
    ‖integrand ρ t x y‖ = Real.exp (y*t) * ‖ρ (pt x y)‖ := by
  simp [integrand, norm_exp, Complex.mul_re, Complex.mul_im]

def horizontal (ρ : ℂ → ℂ) (d t : ℝ) : ℂ := ∫ x : ℝ in Ioi 0, integrand ρ t x (-d)
def vertical (ρ : ℂ → ℂ) (d t : ℝ) : ℂ := ∫ y : ℝ in (-d)..0, integrand ρ t 0 y

theorem norm_horizontal_le (ρ : ℂ → ℂ) (d t : ℝ) :
    ‖horizontal ρ d t‖ ≤ Real.exp (-d*t) * ∫ x : ℝ in Ioi 0, ‖ρ (pt x (-d))‖ := by
  rw [horizontal, ← integral_const_mul]
  simpa only [norm_integrand] using
    (norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0)) (fun x : ℝ => integrand ρ t x (-d)))

theorem vertical_threshold {ρ : ℂ → ℂ} {F : ℝ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hleft : ∀ s ∈ Icc 0 d, ρ (((-s : ℝ) : ℂ)*I) = (Real.sqrt s : ℂ)*F s) (t : ℝ) :
    vertical ρ d t = finiteThreshold F d t := by
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=d) (fun y : ℝ => integrand ρ t 0 y)
  simp only [neg_zero] at h
  rw [vertical, ← h, intervalIntegral.integral_of_le hd, finiteThreshold]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change exp (-I * pt 0 (-s) * t)*ρ (pt 0 (-s)) = _
  simp only [pt,Complex.ofReal_zero,zero_add,Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_exp,Complex.ofReal_neg]
  have he : -I * (-(s:ℂ)*I) * (t:ℂ) = -((t:ℂ)*(s:ℂ)) := by
    linear_combination (s:ℂ)*(t:ℂ)*Complex.I_mul_I
  rw [he]
  have hl := hleft s ⟨hs.1.le,hs.2⟩
  simp only [Complex.ofReal_neg] at hl
  rw [hl]
  ring

private theorem rectangleEdges_ne_interior {a b c d : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    (∀ x : ℝ, (x : ℂ) + (c : ℂ) * I ≠ p) ∧
      (∀ x : ℝ, (x : ℂ) + (d : ℂ) * I ≠ p) ∧
      (∀ y : ℝ, (b : ℂ) + (y : ℂ) * I ≠ p) ∧
      (∀ y : ℝ, (a : ℂ) + (y : ℂ) * I ≠ p) := by
  constructor
  · intro x he
    have h := congrArg Complex.im he
    simp at h
    linarith
  constructor
  · intro x he
    have h := congrArg Complex.im he
    simp at h
    linarith
  constructor
  · intro y he
    have h := congrArg Complex.re he
    simp at h
    linarith
  · intro y he
    have h := congrArg Complex.re he
    simp at h
    linarith

private theorem weighted_integrable {ρ : ℂ → ℂ} {y t : ℝ}
    (h : IntegrableOn (fun x : ℝ => ρ (pt x y)) (Ioi 0)) :
    IntegrableOn (fun x : ℝ => integrand ρ t x y) (Ioi 0) := by
  have he : Continuous (fun x : ℝ => exp (-I * pt x y * t)) := by unfold pt; fun_prop
  apply (h.norm.const_mul (Real.exp (y*t))).mono' (he.aestronglyMeasurable.mul h.aestronglyMeasurable)
  exact Eventually.of_forall (fun x => (norm_integrand ρ t x y).le)

/-- Exact clockwise lower deformation across a simple zero of an entire
energy denominator. The only large-energy hypotheses concern the densities
on the two horizontal rays and decay on the right edge. -/
theorem shift {N D : ℂ → ℂ} {p : ℂ} {d t : ℝ}
    (hp : 0 < p.re) (hlo : -d < p.im) (hhi : p.im < 0) (ht : 0 ≤ t)
    (hNc : ContinuousOn N (Ici 0 ×ℂ Icc (-d) 0))
    (hNa : ∀ z ∈ (Ioi 0 ×ℂ Ioo (-d) 0), AnalyticAt ℂ N z)
    (hD : ∀ z, AnalyticAt ℂ D z) (hr : D p = 0) (hsimple : deriv D p ≠ 0)
    (honly : ∀ z ∈ (Ici 0 ×ℂ Icc (-d) 0), z ≠ p → D z ≠ 0)
    (htop : IntegrableOn (fun x : ℝ => N (pt x 0) / D (pt x 0)) (Ioi 0))
    (hbot : IntegrableOn (fun x : ℝ => N (pt x (-d)) / D (pt x (-d))) (Ioi 0))
    {B : ℝ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ᶠ x : ℝ in atTop, ∀ y ∈ Icc (-d) 0, ‖N (pt x y) / D (pt x y)‖ ≤ B x) :
    let ρ := fun z => N z / D z
    fullFourier ρ t = exp (-I*p*t) * (-(2*(Real.pi:ℂ)*I)*(N p / deriv D p))
      - I * vertical ρ d t + horizontal ρ d t := by
  let ρ := fun z => N z / D z
  let k := fun z : ℂ => exp (-I*z*t)
  let L := dslope D p
  have hd : 0 < d := by linarith
  have hLa (z : ℂ) : AnalyticAt ℂ L z := Twilight.analyticAt_dslope_of_analyticAt (hD p) (hD z)
  have hLn (z : ℂ) (hz : z ∈ (Ici 0 ×ℂ Icc (-d) 0)) : L z ≠ 0 := by
    by_cases he : z = p
    · simpa [L, he] using hsimple
    · simp [L, dslope_of_ne D he, slope, hr, sub_ne_zero.mpr he, honly z hz he]
  let f := fun z => k z * (N z / L z)
  have hka (z : ℂ) : AnalyticAt ℂ k z := by dsimp [k]; fun_prop
  have hkc : Continuous k := continuous_iff_continuousAt.mpr (fun z => (hka z).continuousAt)
  have hfc : ContinuousOn f (Ici 0 ×ℂ Icc (-d) 0) :=
    hkc.continuousOn.mul (hNc.div (fun z _ => (hLa z).continuousAt.continuousWithinAt) hLn)
  have hfa (z : ℂ) (hz : z ∈ (Ioi 0 ×ℂ Ioo (-d) 0)) : AnalyticAt ℂ f z :=
    (hka z).mul ((hNa z hz).div (hLa z) (hLn z ⟨(show 0 < z.re from hz.1).le,hz.2.1.le,hz.2.2.le⟩))
  have heq (z : ℂ) (hne : z ≠ p) : (z-p)⁻¹ • f z = k z * ρ z := by
    simp only [f,L,ρ, dslope_of_ne D hne, slope, vsub_eq_sub,hr,sub_zero,smul_eq_mul]
    by_cases hDz : D z = 0
    · simp [hDz]
    · field_simp [sub_ne_zero.mpr hne, hDz]
  have hlimR : Tendsto (fun R : ℝ => ∫ y : ℝ in (-d)..0, integrand ρ t R y) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun R : ℝ => B R*d)
    · filter_upwards [hbound] with R hR
      have hv : ∀ y ∈ Ι (-d) (0:ℝ), ‖integrand ρ t R y‖ ≤ B R := by
        intro y hy
        have hyy : y ∈ Icc (-d) 0 := uIcc_of_le (by linarith : -d ≤ 0) ▸ uIoc_subset_uIcc hy
        rw [norm_integrand]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg hyy.2 ht))).trans (hR y hyy)
      simpa [abs_of_nonneg hd.le] using intervalIntegral.norm_integral_le_of_norm_le_const hv
    · simpa using hB.mul_const d
  let res := (2*(Real.pi:ℂ)*I)*f p
  have hEq : ∀ᶠ R : ℝ in atTop,
      (∫ x : ℝ in (0:ℝ)..R, integrand ρ t x 0) =
      (∫ x : ℝ in (0:ℝ)..R, integrand ρ t x (-d)) + I*(∫ y : ℝ in (-d)..0, integrand ρ t R y) -
        I*vertical ρ d t - res := by
    filter_upwards [eventually_gt_atTop p.re] with R hR
    have hr0 := hp.trans hR
    have hd0 := (hlo.trans hhi).le
    have hn := rectangleEdges_ne_interior hp hR hlo hhi
    have hh := Twilight.boundary_rectangle_cauchy (f:=f) hp hR hlo hhi (by
      rw [uIcc_of_le hr0.le, uIcc_of_le hd0]
      exact hfc.mono (fun z hz => ⟨hz.1.1,hz.2⟩)) (fun z hz => hfa z ⟨hz.1.1,hz.2⟩)
    have hc := Twilight.rectangleIntegral_congr (f:=fun z => (z-p)⁻¹ • f z) (g:=fun z => k z * ρ z)
      (fun x (_ : x ∈ uIcc 0 R) => heq _ (hn.1 x))
      (fun x _ => heq _ (hn.2.1 x)) (fun y _ => heq _ (hn.2.2.1 y)) (fun y _ => heq _ (hn.2.2.2 y))
    rw [hc] at hh
    change (∫ x : ℝ in (0:ℝ)..R, integrand ρ t x (-d)) - (∫ x : ℝ in (0:ℝ)..R, integrand ρ t x 0) +
      I*(∫ y : ℝ in (-d)..0, integrand ρ t R y) - I*vertical ρ d t = res at hh
    linear_combination -hh
  have hbotR := intervalIntegral_tendsto_integral_Ioi (0:ℝ) (weighted_integrable (ρ:=ρ) (t:=t) hbot) tendsto_id
  have htopR := intervalIntegral_tendsto_integral_Ioi (0:ℝ) (weighted_integrable (ρ:=ρ) (t:=t) htop) tendsto_id
  have hlim := ((hbotR.add (hlimR.const_mul I)).sub_const (I*vertical ρ d t)).sub_const res
  simp only [mul_zero,add_zero] at hlim
  have he := tendsto_nhds_unique htopR (hlim.congr' (hEq.mono (fun _ he => he.symm)))
  change fullFourier ρ t = _
  have htop_eq : fullFourier ρ t = horizontal ρ d t - I*vertical ρ d t - res := by
    simpa [fullFourier, horizontal, integrand, pt] using he
  rw [htop_eq]
  simp only [res, f, L, dslope_same, k, ρ]
  ring

end ABCFormal.MovingContour
