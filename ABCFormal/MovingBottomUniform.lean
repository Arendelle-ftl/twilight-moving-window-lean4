import ABCFormal.MovingBottomApply

noncomputable section
namespace ABCFormal.MovingBottom
open Set Filter Complex MeasureTheory ProfileBox ProfileBasis ProfileTransfer ProfileEndpoint
open ProfileModel ProfileModel.Barrier ProfileCap ProfilePoleCap
open scoped Topology Interval

theorem width_bounds (B : Barrier) {P : ℝ→ℂ} (hp : B.GroundPole P) :
    ∀ᶠ q in atTop, 0<2*Gamma P q ∧ 2*Gamma P q≤1 ∧ 2+1/(2*Gamma P q)≤B.K q^3 := by
  let w := 4*(freq B.a)^3/B.a
  have hw : 0<w := div_pos (mul_pos (by norm_num) (pow_pos (freq_pos B.well_pos) _)) B.well_pos
  filter_upwards [hp.width.eventually_const_lt (show w/2<w by linarith),
    hp.width.eventually_lt_const (show w<w+1 by linarith),
    B.K_top.eventually_ge_atTop (2*(w+1)),B.K_top.eventually_ge_atTop (2+1/w),
    B.K_top.eventually_ge_atTop 1] with q hlo hhi hK₁ hK₂ hK
  have hKp : 0 < B.K q := zero_lt_one.trans_le hK
  have hG : 0 < Gamma P q := by
    apply pos_of_mul_pos_right (lt_trans (half_pos hw) hlo) (sq_nonneg _)
  have hδ : 0<2*Gamma P q := by positivity
  have hKsq : B.K q ≤ B.K q^2 := by nlinarith [sq_nonneg (B.K q-1)]
  refine ⟨hδ,?_,?_⟩
  · by_contra! H
    nlinarith only [hK₁,hKsq,hhi,mul_lt_mul_of_pos_left H (sq_pos_of_pos hKp)]
  have hd : 1/(2*Gamma P q) ≤ B.K q^2/w := by
    rw [div_le_div_iff₀ hδ hw]
    linarith only [hlo]
  calc _ ≤ 2+B.K q^2/w := by linarith
       _ ≤ (2+1/w)*B.K q^2 := by
         rw [add_mul,one_div,div_eq_mul_inv]
         nlinarith only [hKsq,hK]
       _ ≤ B.K q*B.K q^2 := mul_le_mul_of_nonneg_right hK₂ (sq_nonneg _)
       _ = _ := by ring

theorem meas_density (B : Barrier) (q x δ : ℝ) (J : ℂ→ℂ)
    (han : ∀ z:ℂ, 0≤z.re → AnalyticAt ℂ J z)
    (hJ : ∀ E≥0, pairBound B q (bottom E δ) (B.K q^2)) :
    AEStronglyMeasurable (fun E => rootEnergy (bottom E δ)*
      sourceDensity (neumann B.finite q) (dirichlet B.finite q) B.a B.d x J (bottom E δ))
      (volume.restrict (Ioi 0)) := by
  have hc : Continuous (fun E : ℝ => bottom E δ) := Complex.continuous_ofReal.sub continuous_const
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro E hE
  let z := bottom E δ
  have hz : 0≤z.re := by simpa only [z,bottom_re] using (show 0≤E from le_of_lt hE)
  have hdel : delta (neumann B.finite q) (dirichlet B.finite q) B.a B.d z ≠ 0 := by
    have h := pair (neumann B.finite q) (dirichlet B.finite q) B.a B.d (rootEnergy z)
    rw [show rootEnergy z^2=z from Twilight.energySqrt_sq z] at h
    rw [←h]
    exact mul_ne_zero (hJ E (le_of_lt hE)).1 (hJ E (le_of_lt hE)).2.1
  have hr : ContinuousAt (fun w => rootEnergy w * sourceDensity (neumann B.finite q) (dirichlet B.finite q) B.a B.d x J w) z :=
    (rootEnergy_regular hz).mul
    (((Square.well_analytic 0 x z).mul (han z hz)).div
      ((analyticAt_const (v:=(Real.pi:ℂ))).mul (delta_analytic (neumann B.finite q) (dirichlet B.finite q) B.a B.d z))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hdel)).continuousAt
  exact (hr.comp (f:=fun E : ℝ => bottom E δ) hc.continuousAt).continuousWithinAt

set_option maxHeartbeats 700000 in
/-- The bottom-contour L¹ bounds for the two normalized preparations,
uniform over the full detector, from the common inverse determinant estimate. -/
theorem uniform_of_inverse (B : Barrier) {P : ℝ→ℂ} (hp : B.GroundPole P)
    {k : ℝ→ℝ} {vc : ℝ} (hvc : 0<vc) (g : B.CappedGround vc k)
    (hJ : ∀ᶠ q in atTop, ∀ E≥0, pairBound B q (bottom E (2*Gamma P q)) (B.K q^2)) :
    let e := fun q => k q^2
    let h := fun q => rootH vc q (k q)
    ∀ᶠ q in atTop, ∀ x∈Icc 0 B.a,
      (∫ E in Ioi (0:ℝ), ‖rootEnergy (bottom E (2*Gamma P q))*B.multiplier q x (bottom E (2*Gamma P q))‖) ≤ B.K q^8 ∧
      (∫ E in Ioi (0:ℝ), ‖rootEnergy (bottom E (2*Gamma P q))*B.capMultiplier e h q x (bottom E (2*Gamma P q))‖) ≤ B.K q^8 := by
  let e := fun q => k q^2
  let h := fun q => rootH vc q (k q)
  let R₀ := 2*((freq B.a)^2+1)
  obtain ⟨R,C,hR,hR₀,hC,hfree⟩ := free_factors B R₀
  let M := ∫ E in Ioi (0:ℝ), majorant R E
  have hM : 0≤M := by
    apply integral_nonneg
    intro E
    dsimp [majorant]
    split_ifs with hE
    · exact zero_le_one
    · exact Real.rpow_nonneg (zero_le_one.trans (hR.trans (le_of_not_ge hE))) _
  have hC0 := zero_le_one.trans hC
  have he := (g.near.pow 2).eventually_lt_const (show (freq B.a)^2<(freq B.a)^2+1 by linarith)
  filter_upwards [hJ,he,g.mode,g.decay.eventually_ge_atTop 1,width_bounds B hp,
    capWeight_eventually B hvc g,B.K_top.eventually_ge_atTop 1,
    B.K_top.eventually_ge_atTop (C^2*M)] with q hJq heq hmode hh hδ hWeight hK hKM x hx
  let δ := 2*Gamma P q
  have hKp := zero_lt_one.trans_le hK
  have hm (E : ℝ) (hE : 0<E) : 0≤majorant R E := by dsimp [majorant];split <;> positivity
  have hz (E : ℝ) : |(bottom E δ).im|≤1 := by simpa only [δ,bottom_im,abs_neg,abs_of_pos hδ.1] using hδ.2.1
  obtain ⟨_,hh0,_,_,hr,hy⟩ := hmode
  have hR0 := zero_lt_one.trans_le hR
  have hw : C≤C^2 := by nlinarith [sq_nonneg (C-1)]
  have hπ : 1≤Real.pi := by linarith [Real.pi_gt_three]
  have hfinal : C^2*B.K q^6*M ≤ B.K q^8 := by
    calc _ = (C^2*M)*B.K q^6 := by ring
         _ ≤ B.K q*B.K q^6 := mul_le_mul_of_nonneg_right hKM (by positivity)
         _ ≤ B.K q^8 := by
           rw [show B.K q*B.K q^6=B.K q^7 by ring]
           exact pow_le_pow_right₀ hK (by decide)
  constructor
  · apply le_trans _ hfinal
    apply (integrate_majorant hR0 (meas_density B q x δ (projection B.a)
      (fun z _ => projection_analytic B.well_pos.le z) hJq) ?_).2
    intro E hE
    obtain ⟨hu,_,hproj⟩ := hfree (bottom E δ) (by simpa using hE.le) (hz E) x hx
    have H := box_point B (hJq E hE.le) hu hproj
    rw [bottom_re] at H
    change ‖rootEnergy (bottom E δ)*B.multiplier q x (bottom E δ)‖ ≤ _
    apply H.trans
    have hma := hm E hE
    apply (div_le_self (by positivity) hπ).trans
    have ht := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (show 4≤6 by decide))
      (mul_nonneg (sq_nonneg C) (hm E hE))
    linarith only [ht]
  · apply le_trans _ hfinal
    apply (integrate_majorant hR0 (meas_density B q x δ (B.capEnergy e h q)
      (B.cap_energy_inputs (e:=e) (h:=h) (q:=q) hh0 hr).1 hJq) ?_).2
    intro E hE
    let z := bottom E δ
    have hre : 0≤z.re := by simpa only [z,bottom_re] using hE.le
    obtain ⟨hu,hv,_⟩ := hfree z hre (hz E) x hx
    have hdn := cap_denominator (e:=e q) hR (show 2*e q≤R by change k q ^ 2 < (freq B.a)^2+1 at heq; dsimp only [e]; exact (mul_le_mul_of_nonneg_left heq.le (by norm_num : (0:ℝ)≤2)).trans hR₀)
      (h:=h q) hh hδ.1 hre (bottom_im _ _)
    have hd1 : (e q:ℂ)-z ≠ 0 := by
      intro H; have hh' := congrArg Complex.im H
      simp [z,Complex.sub_im,bottom_im] at hh'
      exact (show δ≠0 from hδ.1.ne') hh'
    have hd2 : (h q:ℂ)^2+z ≠ 0 := by
      intro H; have hh' := congrArg Complex.re H
      rw [←Complex.ofReal_pow,Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hh'
      nlinarith [sq_nonneg (h q-1)]
    have H := cap_point B (e:=e) (h:=h) (q:=q) hr (hJq E hE.le) hu hv (mul_ne_zero hd1 hd2) hdn hWeight
    change ‖rootEnergy z*B.capMultiplier e h q x z‖ ≤ _
    apply H.trans
    have hma := hm E hE
    have heZ : majorant R z.re = majorant R E := by simp only [z,bottom_re]
    rw [heZ]
    have hΓpos : 0<2*Gamma P q := hδ.1
    apply (div_le_self (by positivity) hπ).trans
    calc _ ≤ C*B.K q^2*B.K q*(B.K q^3*majorant R E) := by gcongr; exact hδ.2.2
         _ = C*B.K q^6*majorant R E := by ring
         _ ≤ _ := by gcongr

end ABCFormal.MovingBottom
