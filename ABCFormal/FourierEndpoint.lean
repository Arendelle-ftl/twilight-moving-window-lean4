import ABCFormal.Threshold
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Real Fourier integrals with a regular threshold and a tapered upper endpoint

A finite rectangle contour argument proves an actual real-energy Fourier
asymptotic. The lower-energy edge has a square-root density. The right-hand
boundary condition describes a taper: it has zero square-root coefficient
there. The bottom contributes exponentially little. These conditions impose
no equality between two integrals or asymptotic hypothesis on their values.
-/
noncomputable section
namespace ABCFormal
open Set Filter MeasureTheory Complex
open scoped Topology Interval

private def osc (t : ℝ) (z : ℂ) : ℂ := Complex.exp (-I * z * t)

private theorem osc_norm (t : ℝ) (z : ℂ) : ‖osc t z‖ = Real.exp (z.im * t) := by
  simp [osc, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem osc_down (t x s : ℝ) :
    osc t ((x : ℂ) + ((-s : ℝ) : ℂ) * I) =
      osc t x * (Real.exp (-(t*s)) : ℝ) := by
  unfold osc
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (s:ℂ)*(t:ℂ) * Complex.I_mul_I

private theorem fourier_vertical {ρ : ℂ → ℂ} {F : ℝ → ℂ} {d : ℝ}
    (hd : 0 < d) (x t : ℝ)
    (hF : ∀ s ∈ Icc 0 d, ρ ((x : ℂ) + ((-s : ℝ) : ℂ) * I) = (Real.sqrt s : ℂ) * F s) :
    (∫ y : ℝ in (-d)..0, osc t ((x : ℂ) + (y : ℂ)*I) * ρ ((x : ℂ)+(y : ℂ)*I)) =
      osc t x * finiteThreshold F d t := by
  have hc := intervalIntegral.integral_comp_neg (a := 0) (b := d)
    (fun y : ℝ => osc t ((x : ℂ) + (y : ℂ)*I) * ρ ((x : ℂ)+(y : ℂ)*I))
  simp only [neg_zero] at hc
  rw [← hc, intervalIntegral.integral_of_le hd.le, finiteThreshold, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp only
  rw [osc_down, hF s ⟨hs.1.le,hs.2⟩, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- The Fourier transform of a compact, tapered energy band. The frequency is
in the convention exp(-i E t). The phase -i coming from the downward contour
orientation is explicit, and F 0 includes the square-root phase. -/
theorem fourier_tapered_endpoint {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {ρ : ℂ → ℂ} {F G : ℝ → ℂ}
    (hc : ContinuousOn ρ (Icc 0 L ×ℂ Icc (-d) 0))
    (ha : DifferentiableOn ℂ ρ (Ioo 0 L ×ℂ Ioo (-d) 0))
    (hF : ContinuousOn F (Icc 0 d)) (hG : ContinuousOn G (Icc 0 d)) (hg : G 0 = 0)
    (hl : ∀ s ∈ Icc 0 d, ρ ((0 : ℂ) + ((-s : ℝ) : ℂ)*I) = (Real.sqrt s : ℂ)*F s)
    (hr : ∀ s ∈ Icc 0 d, ρ ((L : ℂ) + ((-s : ℝ) : ℂ)*I) = (Real.sqrt s : ℂ)*G s) :
    Tendsto (fun t : ℝ => t ^ (3/2 : ℝ) •
        (∫ x : ℝ in (0 : ℝ)..L, Complex.exp (-I * (x : ℂ) * t) * ρ x))
      atTop (𝓝 (-I * ((Real.sqrt Real.pi / 2) • F 0))) := by
  let bot : ℝ → ℂ := fun t => ∫ x : ℝ in (0 : ℝ)..L,
    osc t ((x : ℂ)+((-d:ℝ):ℂ)*I) * ρ ((x : ℂ)+((-d:ℝ):ℂ)*I)
  have hBcond : ContinuousOn (fun x : ℝ => ρ ((x:ℂ)+((-d:ℝ):ℂ)*I)) (Icc 0 L) := by
    refine hc.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
    intro x hx
    refine ⟨?_, ?_⟩ <;> simp [hx, hd.le]
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hBcond
  have hbot (t : ℝ) : ‖bot t‖ ≤ (Real.exp (-d*t)*M)*L := by
    have hb : ∀ x ∈ Ι (0:ℝ) L,
        ‖osc t ((x:ℂ)+((-d:ℝ):ℂ)*I) * ρ ((x:ℂ)+((-d:ℝ):ℂ)*I)‖ ≤ Real.exp (-d*t)*M := by
      intro x hx
      rw [norm_mul, osc_norm]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (hM x (uIcc_of_le hL.le ▸ uIoc_subset_uIcc hx))
        (Real.exp_pos _).le
    simpa [bot, hL.le, abs_of_pos hL] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hbott : Tendsto (fun t : ℝ => t ^ (3/2 : ℝ) • bot t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t : ℝ => (t ^ (3/2 : ℝ)*Real.exp (-d*t))*(M*L))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht.le _)]
      convert mul_le_mul_of_nonneg_left (hbot t) (Real.rpow_nonneg ht.le (3/2)) using 1; ring
    · simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/2) d hd).mul_const (M*L)
  have hid (t : ℝ) :
      (∫ x : ℝ in (0:ℝ)..L, osc t (x:ℂ)*ρ x) =
        bot t + I * (osc t L * finiteThreshold G d t) - I * finiteThreshold F d t := by
    let f : ℂ → ℂ := fun z => osc t z * ρ z
    have hp : Continuous (osc t) := by unfold osc; fun_prop
    have hpd : Differentiable ℂ (osc t) := by unfold osc; fun_prop
    let v : ℂ := ((-d:ℝ):ℂ) * I
    have hre : v.re=0 := by simp [v]
    have him : v.im= -d := by simp [v]
    have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f v (L:ℂ)
      (by simpa [f, Pi.mul_def, hre,him,uIcc_of_le hL.le,uIcc_of_le (neg_nonpos.mpr hd.le)]
            using! (hp.continuousOn.mul hc))
      (by simpa [f, Pi.mul_def, hre,him,min_eq_left hL.le,max_eq_right hL.le,
            min_eq_left (neg_nonpos.mpr hd.le),max_eq_right (neg_nonpos.mpr hd.le)]
            using! (hpd.differentiableOn.mul ha))
    simp only [hre,him,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_zero,
      zero_mul,add_zero] at h
    change bot t - (∫ x : ℝ in (0:ℝ)..L, osc t (x:ℂ)*ρ x) +
      I * (∫ y : ℝ in (-d)..0, osc t ((L:ℂ)+(y:ℂ)*I)*ρ ((L:ℂ)+(y:ℂ)*I)) -
      I * (∫ y : ℝ in (-d)..0, osc t ((0:ℂ)+(y:ℂ)*I)*ρ ((0:ℂ)+(y:ℂ)*I)) = 0 at h
    have hvzero := fourier_vertical hd (0:ℝ) t hl
    simp only [Complex.ofReal_zero] at hvzero
    rw [fourier_vertical hd L t hr, hvzero] at h
    have hz : osc t 0 = 1 := by simp [osc]
    rw [hz,one_mul] at h
    linear_combination -h
  have hgt := finiteThreshold_limit hd hG
  rw [hg,smul_zero] at hgt
  have hg0 : Tendsto (fun t:ℝ => osc t L * (t ^ (3/2 : ℝ) • finiteThreshold G d t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_mul,osc_norm] using (tendsto_zero_iff_norm_tendsto_zero.mp hgt)
  have htotal := (hbott.add (hg0.const_mul I)).sub ((finiteThreshold_limit hd hF).const_mul I)
  simp only [mul_zero,add_zero,zero_sub] at htotal
  rw [neg_mul]
  apply htotal.congr
  intro t
  change _ = t ^ (3/2 : ℝ) • (∫ x : ℝ in (0:ℝ)..L, osc t (x:ℂ)*ρ x)
  rw [hid,smul_sub,smul_add]
  simp only [Complex.real_smul]
  ring

/-- The principal square root on the lower side of the energy plane. -/
def rootEnergy (z : ℂ) : ℂ := z ^ (1/2 : ℂ)

theorem rootEnergy_regular {z : ℂ} (h : 0 ≤ z.re) : ContinuousAt rootEnergy z :=
  Complex.continuousAt_cpow_const_of_re_pos (Or.inl h) (by norm_num)

theorem rootEnergy_rotated (s : ℝ) (hs : 0 ≤ s) :
    rootEnergy (((-s : ℝ) : ℂ)*I) = (Real.sqrt s : ℂ)*rootEnergy (-I) := by
  rcases hs.eq_or_lt with rfl | hp
  · simp [rootEnergy]
  have hz : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hi : -I ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have hc : (((-s : ℝ) : ℂ)*I) = (s : ℂ)*(-I) := by push_cast; ring
  rw [hc]
  unfold rootEnergy
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hp.le]
  push_cast
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz hi), Complex.log_ofReal_mul hp hi,
    add_mul, Complex.exp_add, Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hi,
    Complex.ofReal_log hp.le]

/-- Real Fourier endpoint theorem for the energy density
`sqrt E * A(E) * (L-E)` on `[0,L]`. Holomorphy on the interior of a small
rectangle suffices; all contour estimates are conclusions. -/
theorem fourier_sqrt_endpoint {L d : ℝ} (hL : 0 < L) (hd : 0 < d) {A : ℂ → ℂ}
    (hc : ContinuousOn A (Icc 0 L ×ℂ Icc (-d) 0))
    (ha : DifferentiableOn ℂ A (Ioo 0 L ×ℂ Ioo (-d) 0)) :
    Tendsto (fun t : ℝ => t ^ (3/2 : ℝ) • (∫ x : ℝ in (0:ℝ)..L,
      Complex.exp (-I*(x:ℂ)*t)*(((L:ℂ)-x)*(Real.sqrt x : ℂ)*A x)))
      atTop (𝓝 (-I * ((Real.sqrt Real.pi / 2) • ((L : ℂ)*rootEnergy (-I)*A 0)))) := by
  let R := Icc (0:ℝ) L ×ℂ Icc (-d) 0
  let v (x s : ℝ) : ℂ := x + ((-s:ℝ):ℂ)*I
  have hv (x : ℝ) : Continuous (v x) := by dsimp [v]; fun_prop
  have hmaps {x : ℝ} (hx : x ∈ Icc (0:ℝ) L) : MapsTo (v x) (Icc 0 d) R := by
    intro s hs
    change (v x s).re ∈ Icc 0 L ∧ (v x s).im ∈ Icc (-d) 0
    simp only [v, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    exact ⟨hx, neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩
  have hr : ContinuousOn rootEnergy R := fun z hz => (rootEnergy_regular hz.1.1).continuousWithinAt
  have hrd : DifferentiableOn ℂ rootEnergy (Ioo 0 L ×ℂ Ioo (-d) 0) := fun z hz =>
    (differentiableAt_id.cpow_const (c := (1/2:ℂ)) (Or.inl hz.1.1)).differentiableWithinAt
  let ρ (z : ℂ) := ((L:ℂ)-z)*rootEnergy z*A z
  have hρc : ContinuousOn ρ R := (continuousOn_const.sub continuousOn_id).mul hr |>.mul hc
  have hρa : DifferentiableOn ℂ ρ (Ioo 0 L ×ℂ Ioo (-d) 0) :=
    ((differentiableOn_const (L:ℂ)).sub differentiableOn_id).mul hrd |>.mul ha
  let F (s : ℝ) := ((L:ℂ)-v 0 s)*rootEnergy (-I)*A (v 0 s)
  let G (s : ℝ) := (Real.sqrt s:ℂ)*I*rootEnergy (v L s)*A (v L s)
  have hm0 := hmaps (left_mem_Icc.mpr hL.le)
  have hmL := hmaps (right_mem_Icc.mpr hL.le)
  have hF : ContinuousOn F (Icc 0 d) :=
    (((continuousOn_const.sub (hv 0).continuousOn).mul continuousOn_const).mul
      (hc.comp (hv 0).continuousOn hm0))
  have hG : ContinuousOn G (Icc 0 d) :=
    ((((Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn.mul
        continuousOn_const).mul (hr.comp (hv L).continuousOn hmL)).mul
        (hc.comp (hv L).continuousOn hmL))
  have hleft (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) :
      ρ ((0:ℂ)+((-s:ℝ):ℂ)*I) = (Real.sqrt s:ℂ)*F s := by
    simp only [ρ,F,v,Complex.ofReal_zero,zero_add,rootEnergy_rotated s hs.1]; ring
  have hright (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) :
      ρ ((L:ℂ)+((-s:ℝ):ℂ)*I) = (Real.sqrt s:ℂ)*G s := by
    have hs2 : (Real.sqrt s:ℂ)^2 = (s:ℂ) := by exact_mod_cast Real.sq_sqrt hs.1
    simp only [ρ,G,v,Complex.ofReal_neg]
    linear_combination -I*rootEnergy ((L:ℂ)+(-(s:ℂ))*I)*A ((L:ℂ)+(-(s:ℂ))*I)*hs2
  have h := fourier_tapered_endpoint hL hd hρc hρa hF hG (by simp [G]) hleft hright
  simp only [F,v,neg_zero,Complex.ofReal_zero, zero_mul, add_zero, sub_zero] at h
  apply h.congr
  intro t
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hx0 : 0 ≤ x := (uIcc_of_le hL.le ▸ hx).1
  have hrs : rootEnergy x = (Real.sqrt x:ℂ) := by
    rw [rootEnergy,Real.sqrt_eq_rpow, Complex.ofReal_cpow hx0]; push_cast; rfl
  simp [ρ,hrs]

/-- The threshold coefficient is nonzero for a positive window length iff the
regular spectral multiplier has nonzero threshold value. -/
theorem fourier_sqrt_coefficient_ne_zero_iff {L : ℝ} (hL : 0 < L) (a : ℂ) :
    (-I * ((Real.sqrt Real.pi / 2) • ((L : ℂ)*rootEnergy (-I)*a)) ≠ 0) ↔ a ≠ 0 := by
  have hr : rootEnergy (-I) ≠ 0 := by simp [rootEnergy, Complex.cpow_eq_zero_iff, I_ne_zero]
  simp [Complex.real_smul, hr, hL.ne', I_ne_zero, Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- Unit-height triangular window, supported on the real energies `[0,L]`. -/
def windowFourier (A : ℂ → ℂ) (L t : ℝ) : ℂ :=
  ∫ x : ℝ in (0:ℝ)..L,
    Complex.exp (-I*(x:ℂ)*t)*((1-(x:ℂ)/L)*(Real.sqrt x:ℂ)*A x)

/-- The universal complex phase from the downward contour and the principal square root. -/
def fourierLead (a : ℂ) : ℂ := -I * ((Real.sqrt Real.pi / 2) • (rootEnergy (-I)*a))

theorem fourierLead_ne_zero_iff (a : ℂ) : fourierLead a ≠ 0 ↔ a ≠ 0 := by
  simpa only [Complex.ofReal_one,one_mul,fourierLead] using
    fourier_sqrt_coefficient_ne_zero_iff (by norm_num : 0 < (1:ℝ)) a

/-- With the convention `exp(-iEt)`, the phase is `exp(-3πi/4)`. -/
theorem fourierLead_phase (a : ℂ) :
    fourierLead a = Complex.exp (-(3*(Real.pi:ℂ)/4)*I)*((Real.sqrt Real.pi/2) • a) := by
  have hi : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have hphase : -I * rootEnergy (-I) = Complex.exp (-(3*(Real.pi:ℂ)/4)*I) := by
    rw [rootEnergy, Complex.cpow_def_of_ne_zero hi]
    conv_lhs => lhs; rw [← Complex.exp_log hi]
    rw [← Complex.exp_add, Complex.log_neg_I]
    congr 1
    ring
  rw [← hphase,fourierLead,Complex.real_smul,Complex.real_smul]
  ring

/-- For every sufficiently small positive window, the true real-energy
integral has the same, window-independent leading coefficient. -/
theorem fourier_analytic_endpoint {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℝ, 0 < L → L ≤ ε →
    Tendsto (fun t : ℝ => t ^ (3/2 : ℝ) • windowFourier A L t)
      atTop (𝓝 (fourierLead (A 0))) := by
  obtain ⟨r, hr, h⟩ := hA.exists_ball_analyticOnNhd
  refine ⟨r/4, by positivity, ?_⟩
  intro L hL hLr
  have hc : ∀ z ∈ Icc (0:ℝ) L ×ℂ Icc (-L) 0, AnalyticAt ℂ A z := by
    intro z hz
    apply h
    rw [Metric.mem_ball,dist_zero_right]
    have hsum := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz.1.1, abs_of_nonpos hz.2.2] at hsum
    linarith [hz.1.2, hz.2.1]
  have hi : (Ioo (0:ℝ) L ×ℂ Ioo (-L) 0) ⊆ (Icc (0:ℝ) L ×ℂ Icc (-L) 0) :=
    fun z hz => ⟨⟨hz.1.1.le,hz.1.2.le⟩, hz.2.1.le,hz.2.2.le⟩
  have hn : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hc' : ContinuousOn (fun z => A z / (L:ℂ)) (Icc (0:ℝ) L ×ℂ Icc (-L) 0) :=
    fun z hz => ((hc z hz).continuousAt.div continuousAt_const hn).continuousWithinAt
  have hd' : DifferentiableOn ℂ (fun z => A z / (L:ℂ)) (Ioo (0:ℝ) L ×ℂ Ioo (-L) 0) :=
    fun z hz => ((hc z (hi hz)).differentiableAt.div_const (L:ℂ)).differentiableWithinAt
  have hh := fourier_sqrt_endpoint hL hL hc' hd'
  have hcoef : (L:ℂ)*rootEnergy (-I)*(A 0/(L:ℂ)) = rootEnergy (-I)*A 0 := by field_simp [hn]
  rw [hcoef] at hh
  apply hh.congr
  intro t
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  field_simp [hn]

end ABCFormal
