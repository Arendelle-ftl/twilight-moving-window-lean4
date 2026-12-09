import ABCFormal.ProfileActionCapRay
import ABCFormal.ProfileCapStrength

/-! The normalized complete cap transform on bounded complex energy sets,
including paths through the moving Robin eigenvalue. -/
noncomputable section
namespace ABCFormal.ProfileCap
open Set Filter Complex Metric
open scoped Topology

theorem moving_dslope {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ} {e z : ℂ} {X Y : ℝ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop univ)
    (hd : ∀ᶠ q in atTop, DifferentiableOn ℂ (F q) univ)
    (hx : Tendsto X atTop (𝓝 e)) (hy : Tendsto Y atTop (𝓝 z)) :
    Tendsto (fun q => dslope (F q) (X q) (Y q)) atTop (𝓝 (dslope f e z)) := by
  classical
  have along {a : ℂ} {A : ℝ→ℂ} (ha : Tendsto A atTop (𝓝 a)) :
      Tendsto (fun q => F q (A q)) atTop (𝓝 (f a)) := by
    have hc := (hF.differentiableOn hd isOpen_univ).differentiableAt (univ_mem : univ ∈ 𝓝 a)
    have hclose := (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hF a (mem_univ a)).comp
      (tendsto_id.prodMk ha)
    exact (hc.continuousAt.tendsto.comp ha).congr_uniformity hclose
  by_cases h : z=e
  · subst z
    let Y' := fun q => if Y q = X q then X q+(q:ℂ)⁻¹ else Y q
    have hinv : Tendsto (fun q : ℝ => (q:ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0))
    have hy' : Tendsto Y' atTop (𝓝 e) := by
      have hsum := hx.add hinv
      rw [add_zero] at hsum
      exact Tendsto.if (p:=fun q => Y q=X q) (hsum.mono_left inf_le_left) (hy.mono_left inf_le_left)
    have hne : ∀ᶠ q in atTop, Y' q≠X q := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
      by_cases he : Y q=X q
      · simp [Y',he, hq.ne']
      · simp [Y',he]
    have hdiff := moving_divided_difference isOpen_univ (mem_univ e) hF hd hx hy' hne
    have hdpath := (hF.deriv hd isOpen_univ)
    have hdval : Tendsto (fun q => deriv (F q) (X q)) atTop (𝓝 (deriv f e)) := by
      have hc := ((hF.differentiableOn hd isOpen_univ).analyticAt (univ_mem : univ ∈ 𝓝 e)).deriv.continuousAt
      have hclose := (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hdpath e (mem_univ e)).comp
        (tendsto_id.prodMk hx)
      exact (hc.tendsto.comp hx).congr_uniformity hclose
    rw [dslope_same]
    apply (Tendsto.if (p:=fun q => Y q=X q) (hdval.mono_left inf_le_left) (hdiff.mono_left inf_le_left)).congr
    intro q
    by_cases he : Y q = X q
    · simp [he]
    · simp [he,Y',dslope_of_ne,slope_def_field]
  · have hne := (hy.sub hx).eventually_ne (sub_ne_zero.mpr h)
    rw [dslope_of_ne _ h,slope_def_field]
    apply (((along hy).sub (along hx)).div (hy.sub hx) (sub_ne_zero.mpr h)).congr'
    filter_upwards [hne] with q hq
    rw [dslope_of_ne _ (sub_ne_zero.mp hq),slope_def_field]
    rfl

end ABCFormal.ProfileCap

namespace ABCFormal.ProfileModel.Barrier
open Complex Filter Set ProfileTransfer ProfileBasis ProfileBox ProfileCap ProfilePoleCap Square
open scoped Topology Interval
variable (B : ProfileModel.Barrier)

private theorem energyFactor_continuousAt {a m b c z : ℂ} {d : ℂ → ℂ}
    (hn : 1 + z*m ≠ 0) (hd : ContinuousAt d z) :
    ContinuousAt (fun w => -(a/(1+w*m)*b/c)*d w) z := by
  have hl : ContinuousAt (fun w : ℂ => 1+w*m) z := by fun_prop
  exact (((continuousAt_const.div hl hn).mul_const b).div_const c).neg.mul hd

set_option maxHeartbeats 1000000 in
/-- Compact energy limit of the normalized source overlap, with the diagonal
of the divided difference filled by the genuine complex derivative. -/
theorem moving_capEnergy_path {vc : ℝ} (hvc : 0<vc) {k : ℝ→ℝ}
    (g : B.CappedGround vc k) {z : ℂ} {Z : ℝ→ℂ} (hZ : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun q => B.capEnergy (fun r => (k r)^2) (fun r => rootH vc r (k r)) q (Z q))
      atTop (𝓝 (-(scale B.a:ℂ)*dslope (well 0 B.a) ((freq B.a:ℂ)^2) z)) := by
  let e := fun q => (k q)^2
  let h := fun q => rootH vc q (k q)
  let b := B.a+B.d
  let T := B.regular
  let L := B.robinScale h
  let F := fun q z => ((T q).v z b+(h q:ℂ)*(T q).y z b)/(L q:ℂ)
  let M := fun q => (Real.sqrt (B.capMass e h q):ℂ)
  let E := (freq B.a:ℂ)^2
  have he : Tendsto (fun q => (e q:ℂ)) atTop (𝓝 E) := by
    simpa only [E,e,Complex.ofReal_pow,Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (g.near.pow 2)
  have hF : TendstoLocallyUniformlyOn F (well 0 B.a) atTop univ :=
    robin_numerator isOpen_univ (B.K_top.eventually_gt_atTop 0)
      (Eventually.of_forall fun q => zero_lt_one.trans_le ((positive_monotone B.finite B.nonneg q).1 B.d
        (right_mem_Icc.mpr B.width_pos.le))) (g.decay.eventually_ge_atTop 0)
      (fun _ _ _ hh => (B.endpoint_paths hh).2) (fun _ _ _ hh => (B.endpoint_paths hh).1)
  have hd : ∀ q z, DifferentiableAt ℂ (F q) z := fun q z =>
    (((T q).av b z).add (analyticAt_const.mul ((T q).ay b z))).differentiableAt.div_const _
  have hD := moving_dslope hF (Eventually.of_forall fun q z _ => (hd q z).differentiableWithinAt) he hZ
  have hm : Tendsto M atTop (𝓝 ((1/scale B.a:ℝ):ℂ)) := by
    apply Complex.continuous_ofReal.continuousAt.tendsto.comp
    simpa only [Function.comp_def,Real.sqrt_sq (one_div_pos.mpr (scale_pos B.well_pos)).le] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (B.physical_cap_mass_limit hvc g)
  have hinv : Tendsto (fun q => ((h q:ℂ)^2)⁻¹) atTop (𝓝 0) := by
    have H := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp g.decay)
    simpa [h,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp H
  have hfac (A : ℝ→ℂ) {a : ℂ} (hA : Tendsto A atTop (𝓝 a)) :
      Tendsto (fun q => 1+A q*((h q:ℂ)^2)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using (hA.mul hinv).const_add 1
  have hfk := (hfac _ he).div (hfac _ hZ) one_ne_zero
  have hm0 : ((1/scale B.a:ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (one_div_pos.mpr (scale_pos B.well_pos)).ne'
  have HH := (((hfk.mul (B.exit_product g)).div hm hm0).neg.mul hD)
  simp only [div_one,mul_one,one_div,Complex.ofReal_inv,inv_inv] at HH
  apply HH.congr'
  filter_upwards [g.mode,B.K_top.eventually_gt_atTop 0,(hfac _ hZ).eventually_ne one_ne_zero]
    with q hq hK hZnn
  have hl : 0<L q := add_pos_of_pos_of_nonneg hK (mul_nonneg hq.2.1.le
    (zero_le_one.trans ((positive_monotone B.finite B.nonneg q).1 B.d (right_mem_Icc.mpr B.width_pos.le))))
  have hn : (h q:ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.2.1.ne'
  have hz : (h q:ℂ)^2+Z q≠0 := by intro hh; apply hZnn; field_simp [hn]; linear_combination hh
  have hR := hq.2.2.2.2.1
  have hr : (T q).v (e q:ℂ) b= -(h q:ℂ)*(T q).y (e q:ℂ) b := by
    change (T q).v (e q:ℂ) b+(h q:ℂ)*(T q).y (e q:ℂ) b=0 at hR
    linear_combination hR
  let C := fun w : ℂ => -((1+(e q:ℂ)*((h q:ℂ)^2)⁻¹)/(1+w*((h q:ℂ)^2)⁻¹)*
    ((T q).y (e q:ℂ) b*(L q:ℂ))/M q)*dslope (F q) (e q:ℂ) w
  have hds : ContinuousAt (dslope (F q) (e q:ℂ)) (Z q) := by
    by_cases hf : Z q=(e q:ℂ)
    · rw [hf]; exact continuousAt_dslope_same.mpr (hd _ _)
    · exact (continuousAt_dslope_of_ne hf).mpr (hd _ _).continuousAt
  have hC : ContinuousAt C (Z q) := energyFactor_continuousAt
    (a := 1+(e q:ℂ)*((h q:ℂ)^2)⁻¹) (m := ((h q:ℂ)^2)⁻¹)
    (b := (T q).y (e q:ℂ) b*(L q:ℂ)) (c := M q) hZnn hds
  have hJ : ContinuousAt (B.capEnergy e h q) (Z q) :=
    (B.cap_source_analytic q hr hz).continuousAt.div_const _
  apply tendsto_nhds_unique (l:=𝓝[≠] Z q) (f:=C) (hC.tendsto.mono_left nhdsWithin_le_nhds)
  apply (hJ.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have hne : ∀ᶠ w in 𝓝[≠] Z q, w≠(e q:ℂ) := by
    by_cases H : Z q=(e q:ℂ)
    · rw [H]; exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds H).filter_mono nhdsWithin_le_nhds
  filter_upwards [hne,((continuousAt_const.add continuousAt_id).eventually_ne hz).filter_mono
    nhdsWithin_le_nhds] with w hw hzw
  have H : CommonModes b (fun x => (ProfileWall.potential B.U B.a q x:ℂ))
      w (e q) ((T q).y w) ((T q).v w) ((T q).y (e q)) ((T q).v (e q)) :=
    ⟨((T q).cy _).continuousOn,((T q).cv _).continuousOn,((T q).cy _).continuousOn,
      ((T q).cv _).continuousOn,fun x _ => ⟨((T q).dy _ x).mono Ioi_subset_Ici_self,((T q).dv _ x).mono Ioi_subset_Ici_self⟩,
      fun x _ => ⟨((T q).dy _ x).mono Ioi_subset_Ici_self,((T q).dv _ x).mono Ioi_subset_Ici_self⟩,
      (ProfileWall.regular_wall B.finite B.well_pos q _).1,(ProfileWall.regular_wall B.finite B.well_pos q _).1⟩
  have hpair := full_pairing (add_pos B.well_pos B.width_pos).le H hr hzw
  have eq : sourceOverlap (T q) b w (e q) (h q) =
      (((h q:ℂ)^2+(e q:ℂ))*(T q).y (e q) b*((h q:ℂ)*(T q).y w b+(T q).v w b))/
      (((e q:ℂ)-w)*((h q:ℂ)^2+w)) := by
    apply (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hw.symm) hzw)).mpr
    rw [mul_comm]
    exact hpair
  change sourceOverlap (T q) b w (e q) (h q)/M q=C w
  rw [eq]
  dsimp only [C]
  rw [dslope_of_ne _ hw,slope_def_field]
  have hf0 : F q (e q:ℂ)=0 := by simp [F,hr]
  rw [hf0,sub_zero]
  have hl' : (L q:ℂ)≠0 := ofReal_ne_zero.mpr hl.ne'
  change (h q:ℂ)^2+w≠0 at hzw
  have hH : (h q:ℂ)^2≠0 := pow_ne_zero _ hn
  have frac (u : ℂ) : 1+u*((h q:ℂ)^2)⁻¹=((h q:ℂ)^2+u)/(h q:ℂ)^2 := by field_simp [hn]
  rw [frac,frac,div_div_div_cancel_right₀ hH]
  dsimp only [F]
  by_cases hm' : M q=0
  · simp [hm']
  · field_simp [hn,hl',hm',hzw,sub_ne_zero.mpr hw,sub_ne_zero.mpr hw.symm]; ring

end ABCFormal.ProfileModel.Barrier
