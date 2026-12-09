import ABCFormal.FourierEndpoint

/-! A spatial-parameter independent bound for a tapered threshold Fourier
integral. The comparison uses the exact contour identity and the Gamma half
moment on both vertical edges. -/
noncomputable section
namespace ABCFormal
open Set Filter MeasureTheory Complex
open scoped Topology Interval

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

set_option maxHeartbeats 2000000 in
/-- Uniform across all amplitudes satisfying the same three elementary
edge bounds. Each amplitude may depend on a spatial detector parameter. -/
theorem tapered_uniform_bound {L d M : ℝ} (hL : 0<L) (hd : 0<d) (hM : 0≤M) :
    ∀ᶠ t : ℝ in atTop, ∀ (ρ : ℂ→ℂ) (F G : ℝ→ℂ),
    ContinuousOn ρ (Icc 0 L ×ℂ Icc (-d) 0) → DifferentiableOn ℂ ρ (Ioo 0 L ×ℂ Ioo (-d) 0) →
    (∀ x∈Icc 0 L, ‖ρ ((x:ℂ)+((-d:ℝ):ℂ)*I)‖≤M) →
    (∀ s∈Icc 0 d, ‖F s‖≤M ∧ ‖G s‖≤M) →
    (∀ s∈Icc 0 d, ρ (((-s:ℝ):ℂ)*I)=(Real.sqrt s:ℂ)*F s) →
    (∀ s∈Icc 0 d, ρ ((L:ℂ)+((-s:ℝ):ℂ)*I)=(Real.sqrt s:ℂ)*G s) →
    ‖t^(3/2:ℝ) • (∫ u in (0:ℝ)..L, Complex.exp (-I*(u:ℂ)*t)*ρ u)‖ ≤
      M*(L+Real.sqrt Real.pi) := by
  have hex := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/2) d hd
  filter_upwards [eventually_gt_atTop (0:ℝ),hex.eventually (ge_mem_nhds (zero_lt_one' ℝ))] with t ht htop ρ F G hc ha hbot hfg hl hr
  let o := fun z : ℂ => Complex.exp (-I*z*t)
  let a := fun z : ℂ => o z*ρ z
  let bot := ∫ x in (0:ℝ)..L, a ((x:ℂ)+((-d:ℝ):ℂ)*I)
  have no (z : ℂ) : ‖o z‖=Real.exp (z.im*t) := by simp [o,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have bottom : ‖bot‖≤(Real.exp (-d*t)*M)*L := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=L)
      (f:=fun x : ℝ => a ((x:ℂ)+((-d:ℝ):ℂ)*I)) (C:=Real.exp (-d*t)*M) (fun x hx => by
        have hx' : x ∈ Icc 0 L := by
          simpa only [uIcc_of_le hL.le] using uIoc_subset_uIcc hx
        rw [show ‖a ((x:ℂ)+((-d:ℝ):ℂ)*I)‖=‖o ((x:ℂ)+((-d:ℝ):ℂ)*I)‖*‖ρ ((x:ℂ)+((-d:ℝ):ℂ)*I)‖ from norm_mul ..,no]
        simpa using mul_le_mul_of_nonneg_left (hbot x hx') (Real.exp_pos (-d*t)).le)
    simpa [bot,abs_of_pos hL] using h
  have scaled : ‖t^(3/2:ℝ) • bot‖≤M*L := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    apply (mul_le_mul_of_nonneg_left bottom (Real.rpow_nonneg ht.le _)).trans
    calc
      _ = (t^(3/2:ℝ)*Real.exp (-d*t))*(M*L) := by ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hM hL.le) htop
  have hv (x : ℝ) (H : ℝ→ℂ) (h : ∀ s∈Icc 0 d, ρ ((x:ℂ)+((-s:ℝ):ℂ)*I)=(Real.sqrt s:ℂ)*H s) :
      (∫ y : ℝ in (-d)..0,a ((x:ℂ)+(y:ℂ)*I))=o x*finiteThreshold H d t := by
    have hh := intervalIntegral.integral_comp_neg (a:=0) (b:=d) (fun y : ℝ => a ((x:ℂ)+(y:ℂ)*I))
    simp only [neg_zero] at hh
    rw [←hh,intervalIntegral.integral_of_le hd.le,finiteThreshold,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have he : o ((x:ℂ)+((-s:ℝ):ℂ)*I)=o x*(Real.exp (-(t*s)):ℂ) := by
      dsimp [o];rw [Complex.ofReal_exp,←Complex.exp_add];congr 1;push_cast
      linear_combination (s:ℂ)*(t:ℂ)*Complex.I_mul_I
    simp only [a,he,h s ⟨hs.1.le,hs.2⟩,Complex.real_smul,Complex.ofReal_mul];ring
  let v := ((-d:ℝ):ℂ)*I
  have vr : v.re=0 := by simp [v]
  have vi : v.im= -d := by simp [v]
  have oc : Continuous o := by dsimp [o];fun_prop
  have od : Differentiable ℂ o := by dsimp [o];fun_prop
  have eqn := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn a v (L:ℂ)
    (by simpa [a, Pi.mul_def, vr,vi,uIcc_of_le hL.le,uIcc_of_le (neg_nonpos.mpr hd.le)] using! oc.continuousOn.mul hc)
    (by simpa [a, Pi.mul_def, vr,vi,min_eq_left hL.le,max_eq_right hL.le,
      min_eq_left (neg_nonpos.mpr hd.le),max_eq_right (neg_nonpos.mpr hd.le)] using! od.differentiableOn.mul ha)
  simp only [vr,vi,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_zero,zero_mul,add_zero] at eqn
  have ev0 := hv 0 F (by simpa using hl)
  simp only [Complex.ofReal_zero] at ev0
  change bot-(∫ x in (0:ℝ)..L,a x)+I*(∫ y in (-d)..0,a ((L:ℂ)+(y:ℂ)*I))-
    I*(∫ y in (-d)..0,a ((0:ℂ)+(y:ℂ)*I))=0 at eqn
  rw [hv L G hr,ev0] at eqn
  have e0 : o 0=1 := by simp [o]
  rw [e0,one_mul] at eqn
  have heq : (∫ x in (0:ℝ)..L,a x)=bot+I*(o L*finiteThreshold G d t)-I*finiteThreshold F d t := by linear_combination -eqn
  change ‖t^(3/2:ℝ) • (∫ x in (0:ℝ)..L,a x)‖≤_
  rw [heq,smul_sub,smul_add]
  have hFm := finite_bound ht hM (fun _ hs => (hfg _ hs).1)
  have hGm := finite_bound ht hM (fun _ hs => (hfg _ hs).2)
  have htri := (norm_sub_le (t^(3/2:ℝ) • bot+t^(3/2:ℝ) • (I*(o L*finiteThreshold G d t)))
    (t^(3/2:ℝ) • (I*finiteThreshold F d t))).trans
    (add_le_add_left (norm_add_le (t^(3/2:ℝ) • bot) _) _)
  apply htri.trans
  have oL : ‖o (L : ℂ)‖ = 1 := by rw [no]; simp
  simp only [norm_smul,norm_mul,Complex.norm_I,one_mul,oL] at scaled hFm hGm ⊢
  linarith only [scaled,hFm,hGm]

end ABCFormal
