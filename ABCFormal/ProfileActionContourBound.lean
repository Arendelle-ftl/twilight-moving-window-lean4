import ABCFormal.StripFourier
import Mathlib.MeasureTheory.Integral.Prod

/-! A contour-shift bound uniform over an arbitrary family of scalar
densities with the same integrable majorant. It allows a compact spatial
detector to be controlled directly in its square norm. -/
noncomputable section
namespace ABCFormal.ProfileDetector
open Set Filter MeasureTheory Complex
open scoped Topology Interval
private def point (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I
@[simp] private theorem re_point (x y : ℝ) : (point x y).re=x := by simp [point]
@[simp] private theorem im_point (x y : ℝ) : (point x y).im=y := by simp [point]

private def stripIntegrand (ρ : ℂ → ℂ) (t x y : ℝ) : ℂ :=
  Complex.exp (-I * point x y * t)* ρ (point x y)

private theorem stripIntegrand_norm (ρ : ℂ → ℂ) (t x y : ℝ) :
    ‖stripIntegrand ρ t x y‖ = Real.exp (y*t)*‖ρ (point x y)‖ := by
  simp [stripIntegrand, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem strip_remainder {ρ : ℂ → ℂ} {F : ℝ → ℂ} {B : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d) (hc : ContinuousOn ρ (Ici 0 ×ℂ Icc (-d) 0))
    (ha : DifferentiableOn ℂ ρ (Ioi 0 ×ℂ Ioo (-d) 0))
    (hleft : ∀ s ∈ Icc 0 d, ρ (((-s:ℝ):ℂ)*I) = (Real.sqrt s:ℂ)*F s)
    (hB : IntegrableOn B (Ioi 0)) (hB0 : Tendsto B atTop (𝓝 0))
    (bound : ∀ x : ℝ, 0 ≤ x → ∀ y ∈ Icc (-d) 0, ‖ρ ((x:ℂ)+(y:ℂ)*I)‖ ≤ B x) :
    ∀ t : ℝ, 0<t → ‖fullFourier ρ t+I*finiteThreshold F d t‖≤
      Real.exp (-d*t)*(∫ x : ℝ in Ioi 0, B x) := by
  let H := stripIntegrand ρ
  let bot := fun t : ℝ => ∫ x : ℝ in Ioi 0, H t x (-d)
  have HH {t y : ℝ} (hy : y ∈ Icc (-d) 0) :
      IntegrableOn (fun x => H t x y) (Ioi 0) := by
    have hp : Continuous (fun x : ℝ => point x y) := Complex.continuous_ofReal.add continuous_const
    have hm : MapsTo (fun x => point x y) (Ioi 0) (Ici 0 ×ℂ Icc (-d) 0) :=
      fun x hx => ⟨by simpa using hx.le, by simpa using hy⟩
    have hce : Continuous (fun x : ℝ => Complex.exp (-I*point x y*t)) :=
      Complex.continuous_exp.comp ((continuous_const.mul hp).mul continuous_const)
    have hcc : ContinuousOn (fun x => H t x y) (Ioi 0) :=
      hce.continuousOn.mul (hc.comp hp.continuousOn hm)
    apply (hB.const_mul (Real.exp (y*t))).mono' (hcc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (stripIntegrand_norm ρ t x y).le.trans
      (mul_le_mul_of_nonneg_left (bound x (le_of_lt hx) y hy) (Real.exp_pos _).le)
  have hy0 : (0:ℝ) ∈ Icc (-d) 0 := ⟨by linarith, le_rfl⟩
  have hyd : -d ∈ Icc (-d) 0 := ⟨le_rfl, by linarith⟩
  have hbot (t : ℝ) : ‖bot t‖ ≤ Real.exp (-d*t)*(∫ x : ℝ in Ioi 0, B x) := by
    rw [← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (HH hyd).norm (hB.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (stripIntegrand_norm ρ t x (-d)).le.trans
      (mul_le_mul_of_nonneg_left (bound x (le_of_lt hx) _ hyd) (Real.exp_pos _).le)
  have hleftInt (t : ℝ) : (∫ y : ℝ in (-d)..0, H t 0 y) = finiteThreshold F d t := by
    have h := intervalIntegral.integral_comp_neg (a:=0) (b:=d) (fun y : ℝ => H t 0 y)
    simp only [neg_zero] at h
    rw [← h, intervalIntegral.integral_of_le hd.le, finiteThreshold]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change Complex.exp (-I * point 0 (-s) * t)*ρ (point 0 (-s)) = _
    simp only [point,Complex.ofReal_zero,zero_add,Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_exp,Complex.ofReal_neg]
    have he : -I * (-(s:ℂ)*I) * (t:ℂ) = -((t:ℂ)*(s:ℂ)) := by
      linear_combination (s:ℂ)*(t:ℂ)*Complex.I_mul_I
    rw [he]
    have hl := hleft s ⟨hs.1.le,hs.2⟩
    simp only [Complex.ofReal_neg] at hl
    rw [hl]
    ring
  have hid {t : ℝ} (ht : 0 < t) : fullFourier ρ t = bot t - I*finiteThreshold F d t := by
    have htend : Tendsto (fun R : ℝ => ∫ y : ℝ in (-d)..0, H t R y) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a:=fun R : ℝ => B R*d)
      · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
        have hv : ∀ y ∈ Ι (-d) (0:ℝ), ‖H t R y‖ ≤ B R := by
          intro y hy
          have hyy : y ∈ Icc (-d) 0 := uIcc_of_le hyd.2 ▸ uIoc_subset_uIcc hy
          rw [show ‖H t R y‖ = _ from stripIntegrand_norm ρ t R y]
          exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg hyy.2 ht.le))).trans (bound R hR y hyy)
        simpa [abs_of_nonneg hd.le] using intervalIntegral.norm_integral_le_of_norm_le_const hv
      · simpa using hB0.mul_const d
    have hEq : ∀ᶠ R : ℝ in atTop,
        (∫ x : ℝ in (0:ℝ)..R, H t x 0) =
        (∫ x : ℝ in (0:ℝ)..R, H t x (-d)) + I*(∫ y : ℝ in (-d)..0, H t R y) -
          I*finiteThreshold F d t := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      let f : ℂ → ℂ := fun z => Complex.exp (-I*z*t)*ρ z
      have hpc : Continuous (fun z : ℂ => Complex.exp (-I*z*t)) := by fun_prop
      have hpd : Differentiable ℂ (fun z : ℂ => Complex.exp (-I*z*t)) := by fun_prop
      have hab := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
        f (point 0 (-d)) (R:ℂ)
        (by
          simp only [re_point,im_point,Complex.ofReal_re,Complex.ofReal_im,uIcc_of_le hR.le,
            uIcc_of_le hyd.2]
          exact hpc.continuousOn.mul (hc.mono (fun z hz => ⟨hz.1.1,hz.2⟩)))
        (by
          simp only [re_point,im_point,Complex.ofReal_re,Complex.ofReal_im,
            min_eq_left hR.le,max_eq_right hR.le, min_eq_left hyd.2,max_eq_right hyd.2]
          exact hpd.differentiableOn.mul (ha.mono (fun z hz => ⟨hz.1.1,hz.2⟩)))
      simp only [re_point,im_point,Complex.ofReal_re,Complex.ofReal_im] at hab
      change (∫ x : ℝ in (0:ℝ)..R, H t x (-d)) - (∫ x : ℝ in (0:ℝ)..R, H t x 0) +
        I*(∫ y : ℝ in (-d)..0, H t R y) - I*(∫ y : ℝ in (-d)..0, H t 0 y) = 0 at hab
      rw [hleftInt] at hab
      linear_combination -hab
    have hbotR := intervalIntegral_tendsto_integral_Ioi (0:ℝ) (HH (t:=t) hyd) tendsto_id
    have htopR := intervalIntegral_tendsto_integral_Ioi (0:ℝ) (HH (t:=t) hy0) tendsto_id
    have hlim := (hbotR.add (htend.const_mul I)).sub_const (I*finiteThreshold F d t)
    simp only [mul_zero,add_zero] at hlim
    have h := tendsto_nhds_unique htopR (hlim.congr' (hEq.mono (fun _ he => he.symm)))
    simpa [fullFourier, H, stripIntegrand, point, bot] using h
  intro t ht
  simpa only [hid ht,sub_add_cancel] using hbot t

private theorem finite_bound {F : ℝ→ℂ} {d M t : ℝ} (ht : 0<t) (hM : 0≤M)
    (hb : ∀ s∈Icc 0 d, ‖F s‖≤M) :
    ‖t^(3/2:ℝ) • finiteThreshold F d t‖ ≤ (Real.sqrt Real.pi/2)*M := by
  let w := Twilight.laplaceWeight t (1/2)
  have hi := Twilight.laplaceWeight_integrable ht (by norm_num : (-1:ℝ)<1/2)
  have h1 : ‖finiteThreshold F d t‖ ≤ ∫ s in Ioc (0:ℝ) d, w s*M := by
    apply norm_integral_le_of_norm_le ((hi.mono_set Ioc_subset_Ioi_self).mul_const M)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
    change ‖(Real.exp (-(t*s))*Real.sqrt s) • F s‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (hb s ⟨hs.1.le,hs.2⟩) (Twilight.laplaceWeight_nonneg hs.1.le)
  have h2 := setIntegral_mono_set (hi.mul_const M)
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun s hs =>
      mul_nonneg (Twilight.laplaceWeight_nonneg hs.le) hM) (ae_of_all _ (fun x (hx : x∈Ioc (0:ℝ) d) => hx.1))
  change (∫ s in Ioc (0:ℝ) d,w s*M)≤∫ s in Ioi (0:ℝ),w s*M at h2
  have h3 : (∫ s in Ioi (0:ℝ),w s*M) = (Real.sqrt Real.pi/2*t^(-(3/2:ℝ)))*M := by
    rw [integral_mul_const];exact congrArg (·*M) (Twilight.laplace_half_moment ht)
  rw [h3,Real.rpow_neg ht.le] at h2
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  apply (mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg ht.le _)).trans_eq
  field_simp [(Real.rpow_pos_of_pos ht (3/2)).ne']

/-- A common vertical-edge bound and a common horizontal majorant control the
rescaled whole-energy Fourier transform independently of the detector point. -/
theorem uniform_scaled_bound {d M : ℝ} (hd : 0<d) (hM : 0≤M) {B : ℝ→ℝ}
    (hB : IntegrableOn B (Ioi 0)) (hB0 : Tendsto B atTop (𝓝 0)) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ t : ℝ in atTop, ∀ (ρ : ℂ→ℂ) (F : ℝ→ℂ),
      ContinuousOn ρ (Ici 0 ×ℂ Icc (-d) 0) →
      DifferentiableOn ℂ ρ (Ioi 0 ×ℂ Ioo (-d) 0) →
      (∀ s∈Icc 0 d, ‖F s‖≤M) →
      (∀ s∈Icc 0 d, ρ (((-s:ℝ):ℂ)*I)=(Real.sqrt s:ℂ)*F s) →
      (∀ x : ℝ, 0≤x → ∀ y∈Icc (-d) 0, ‖ρ ((x:ℂ)+(y:ℂ)*I)‖≤B x) →
      ‖t^(3/2:ℝ) • fullFourier ρ t‖≤K := by
  let A := |∫ x : ℝ in Ioi 0, B x|
  have hA : 0≤A := abs_nonneg _
  refine ⟨A+(Real.sqrt Real.pi/2)*M,by positivity,?_⟩
  have hex := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/2) d hd
  filter_upwards [eventually_gt_atTop (0:ℝ),hex.eventually (ge_mem_nhds (zero_lt_one' ℝ))]
    with t ht he ρ F hc ha hM' hleft hb
  let z := t^(3/2:ℝ)
  have hz : 0≤z := Real.rpow_nonneg ht.le _
  have hr := strip_remainder hd hc ha hleft hB hB0 hb t ht
  have hcut := finite_bound ht hM hM'
  have hn : ‖z • (fullFourier ρ t+I*finiteThreshold F d t)‖≤A := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
    apply (mul_le_mul_of_nonneg_left hr hz).trans
    calc
      _ ≤ z*(Real.exp (-d*t)*A) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le) hz
      _ = (z*Real.exp (-d*t))*A := by ring
      _ ≤ A := mul_le_of_le_one_left hA he
  rw [show z • fullFourier ρ t=z • (fullFourier ρ t+I*finiteThreshold F d t)-
      I*(z • finiteThreshold F d t) by simp [Complex.real_smul];ring]
  exact (norm_sub_le ..).trans (add_le_add hn (by simpa only [norm_mul,Complex.norm_I,one_mul] using hcut))

end ABCFormal.ProfileDetector
