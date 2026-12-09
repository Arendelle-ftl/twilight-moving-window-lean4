import ABCFormal.PoschlState
import ABCFormal.PoschlPair
import ABCFormal.Volterra

/-! A modulus bound for the complex regular solution using the positive
zero-energy regular solution of the same nonnegative barrier. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries

private theorem component_bound {f df : ℝ → ℂ} {w dw H : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hw : ∀ x, HasDerivAt w (dw x) x)
    (hdf : Continuous df) (hdw : Continuous dw) (hH : Continuous H)
    (h0 : ‖f 0‖ ≤ w 0) {x : ℝ} (hx : 0 ≤ x) (hb : ∀ z ∈ Icc 0 x, ‖df z‖-dw z ≤ H z) :
    ‖f x‖-w x ≤ ∫ z in (0:ℝ)..x, H z := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hf z) (hdf.intervalIntegrable 0 x)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hw z) (hdw.intervalIntegrable 0 x)
  have hm := intervalIntegral.norm_integral_le_integral_norm (f:=df) (μ:=volume) hx
  rw [h1] at hm
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hx ((hdf.norm.sub hdw).intervalIntegrable _ _)
    (hH.intervalIntegrable _ _) hb
  simp only [Pi.sub_apply] at hh
  rw [intervalIntegral.integral_sub (hdf.norm.intervalIntegrable _ _) (hdw.intervalIntegrable _ _),h2] at hh
  linarith [norm_sub_norm_le (f x) (f 0)]

private theorem zero_integral_gronwall {D : ℝ → ℝ} (hD : Continuous D)
    (hpos : ∀ x, 0 ≤ D x) {X K : ℝ} (hX : 0 ≤ X)
    (h : ∀ x ∈ Icc 0 X, D x ≤ K*(∫ z in (0:ℝ)..x, D z)) : D X ≤ 0 := by
  let J := fun x => ∫ z in (0:ℝ)..x, D z
  have hJ (x : ℝ) : HasDerivAt J (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable _ _)
      hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  let e := fun x => exp (-(K*x))
  have he x : HasDerivAt e (-K*e x) x := by
    simpa only [e,Pi.neg_apply,id_eq,mul_one,mul_comm] using (((hasDerivAt_id x).const_mul K).neg.exp)
  have hh := image_le_of_deriv_right_le_deriv_boundary (f:=fun x => J x*e x)
    (f':=fun x => (D x-K*J x)*e x) (B:=fun _ => 0) (B':=fun _ => 0) (a:=0) (b:=X)
    (fun x _ => ((hJ x).mul (he x)).continuousAt.continuousWithinAt)
    (fun x _ => ((hJ x).mul (he x)).hasDerivWithinAt.congr_deriv (by ring))
    (by simp [J]) continuousOn_const (fun x _ => hasDerivWithinAt_const ..)
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h x ⟨hx.1,hx.2.le⟩)) (exp_pos _).le)
    (right_mem_Icc.mpr hX)
  have hJ0 : J X = 0 := le_antisymm (nonpos_of_mul_nonpos_left hh (exp_pos _))
    (intervalIntegral.integral_nonneg hX (fun x _ => hpos x))
  have h' := h X ⟨hX,le_rfl⟩
  change D X ≤ K*J X at h'
  simpa only [hJ0,mul_zero] using h'

/-- Two component comparison for a second-order complex equation and a
real positive supersolution. -/
theorem complex_subsolution_bound {f df ddf : ℝ → ℂ} {w dw ddw A : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : ∀ x, HasDerivAt df (ddf x) x)
    (hw : ∀ x, HasDerivAt w (dw x) x) (hdw : ∀ x, HasDerivAt dw (ddw x) x)
    (hddf : Continuous ddf) (hddw : Continuous ddw) (hA : Continuous A)
    (hf0 : ‖f 0‖ ≤ w 0) (hv0 : ‖df 0‖ ≤ dw 0)
    (hV : ∀ x, 0 ≤ x → 0 ≤ A x) (h1 : ∀ x, 0 ≤ x → ‖ddf x‖ ≤ A x*‖f x‖)
    (h2 : ∀ x, 0 ≤ x → A x*w x ≤ ddw x) {X : ℝ} (hX : 0 ≤ X) :
    ‖f X‖ ≤ w X := by
  let D := fun x => max 0 (‖f x‖-w x)+max 0 (‖df x‖-dw x)
  have cf := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have cd := continuous_iff_continuousAt.mpr (fun x => (hdf x).continuousAt)
  have cw := continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)
  have ce := continuous_iff_continuousAt.mpr (fun x => (hdw x).continuousAt)
  have cD : Continuous D := (continuous_const.max (cf.norm.sub cw)).add (continuous_const.max (cd.norm.sub ce))
  have Dpos (x : ℝ) : 0 ≤ D x := add_nonneg (le_max_left ..) (le_max_left ..)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 X) hA.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl,hX⟩)
  have hD := zero_integral_gronwall cD Dpos hX (K:=1+M) (fun x hx => by
    have a := component_bound hf hw cd ce cD hf0 hx.1 (fun z _ => by
      change _ ≤ max 0 (‖f z‖-w z)+max 0 (‖df z‖-dw z)
      linarith [le_max_right 0 (‖df z‖-dw z),le_max_left 0 (‖f z‖-w z)])
    have b := component_bound (H := fun z => M * D z) hdf hdw hddf hddw
      (continuous_const.mul cD) hv0 hx.1 (fun z hz => by
      have ha : A z ≤ M := (le_abs_self _).trans (hM z ⟨hz.1,hz.2.trans hx.2⟩)
      have hd : ‖f z‖-w z ≤ D z := (le_max_right ..).trans
        (le_add_of_nonneg_right (le_max_left 0 (‖df z‖-dw z)))
      nlinarith only [h1 z hz.1,h2 z hz.1,mul_le_mul_of_nonneg_left hd (hV z hz.1),
        mul_le_mul_of_nonneg_right ha (Dpos z)])
    rw [intervalIntegral.integral_const_mul] at b
    have hp := intervalIntegral.integral_nonneg (μ:=volume) hx.1 (fun z _ => Dpos z)
    have hma := max_le hp a
    have hmb := max_le (mul_nonneg hM0 hp) b
    change max 0 (‖f x‖-w x)+max 0 (‖df x‖-dw x) ≤ _
    linarith only [hma,hmb])
  dsimp [D] at hD
  linarith [le_max_right 0 (‖f X‖-w X),le_max_left 0 (‖df X‖-dw X)]

/-- Real zero-energy regular solution at g=q² dominates the complex pole mode
after multiplication by exp(σx), for all x≥0 and any σ≥‖p‖. -/
theorem pairRegular_modulus_le {q σ : ℝ} (hq : 0 < q) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (hp0 : p ≠ 0) (hσ : ‖p‖ ≤ σ) (B : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    ‖pairRegular (q^2) B p X‖ ≤ exp (σ*X)*(regularValue (q^2) B 0 X).re := by
  let V := fun x : ℝ => q^2/cosh (x-B)^2
  let u := fun x : ℝ => (regularValue (q^2) B 0 x).re
  have hV (x : ℝ) : 0 ≤ V x := by dsimp [V]; positivity
  have hcos : Continuous (fun x : ℝ => cosh (x-B)^2) :=
    (Real.continuous_cosh.comp (continuous_id.sub continuous_const)).pow 2
  have hVC : Continuous V := continuous_const.div hcos
    (fun x => pow_ne_zero 2 (cosh_pos (x-B)).ne')
  have hs0 : 0 ≤ σ := (norm_nonneg _).trans hσ
  obtain ⟨u0,hu1,vC,hiv⟩ := regularValue_spatial_IVP (sq_nonneg q) (p:=0) (by norm_num) B
    (wronskian_zero_ne (sq_pos_of_pos hq) B)
  let v := fun x : ℝ => (vC x).re
  have du (x : ℝ) : HasDerivAt u (v x) x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hiv x).1
  have dv (x : ℝ) : HasDerivAt v (V x*u x) x := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hiv x).2
    simpa only [v,V,u,Function.comp_def,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,Complex.reCLM_apply,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h
  have uc := continuous_iff_continuousAt.mpr (fun x => (du x).continuousAt)
  have vc := continuous_iff_continuousAt.mpr (fun x => (dv x).continuousAt)
  have hu0 : u 0=0 := by simp [u,u0]
  have hv1 : v 0=1 := by simp [v,(hiv 0).1.unique hu1]
  have hs : ABCFormal.DirichletZeroSolution V u v := ⟨uc.continuousOn,vc.continuousOn,hu0,hv1,
    (fun x _ => (du x).hasDerivWithinAt),(fun x _ => (dv x).hasDerivWithinAt)⟩
  have hvpos x (hx : 0 ≤ x) := zero_le_one.trans (hs.lower_bounds (fun z _ => hV z) x hx).2
  let e := fun x : ℝ => exp (σ*x)
  have de (x : ℝ) : HasDerivAt e (σ*e x) x :=
    (by simpa only [e,id_eq,mul_one,mul_comm] using ((hasDerivAt_id x).const_mul σ).exp)
  let w := fun x => e x*u x
  let dw := fun x => e x*(σ*u x+v x)
  let ddw := fun x => e x*((V x+σ^2)*u x+2*σ*v x)
  have hw (x : ℝ) : HasDerivAt w (dw x) x := ((de x).mul (du x)).congr_deriv (by dsimp [dw];ring)
  have hdw (x : ℝ) : HasDerivAt dw (ddw x) x :=
    ((de x).mul (((du x).const_mul σ).add (dv x))).congr_deriv (by dsimp [ddw];ring)
  obtain ⟨df,hf0,hd0,hdata⟩ := pairRegular_spatial_IVP (sq_nonneg q) hp hp0 B
  have hfC := continuous_iff_continuousAt.mpr (fun x => (hdata x).1.continuousAt)
  apply complex_subsolution_bound (A:=fun x => V x+σ^2) (fun x => (hdata x).1)
    (fun x => (hdata x).2) hw hdw _ _ (hVC.add continuous_const) _ _
    (fun x _ => add_nonneg (hV x) (sq_nonneg σ)) _ _ hX
  · exact ((Complex.continuous_ofReal.comp hVC).sub continuous_const).mul hfC
  · exact (continuous_iff_continuousAt.mpr (fun x => (de x).continuousAt)).mul
      (((hVC.add continuous_const).mul uc).add (continuous_const.mul vc))
  · simp [w,e,hu0,hf0]
  · simp [dw,e,hu0,hv1,hd0]
  · intro x hx
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    change ‖(V x:ℂ)‖+‖p^2‖ ≤ V x+σ^2
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hV x),norm_pow] using
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg p) hσ 2) (V x))
  · intro x hx
    dsimp [w,ddw]
    nlinarith only [mul_nonneg (exp_pos (σ*x)).le (mul_nonneg hs0 (hvpos x hx))]

end ABCFormal.PoschlSeries
