import ABCFormal.ProfileCapTotalMass

/-! Absolute size of the wall-normalized capped overlap. The exit value
times K+h A(0) is recovered from determinant one, before normalization. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Complex Filter Set ProfileBox ProfileTransfer ProfileBasis ProfilePoleCap ProfileCap Square
open scoped Topology Interval
variable (B : ProfileModel.Barrier)

def robinScale (h : ℝ → ℝ) (q : ℝ) : ℝ := B.K q + h q*c B.finite q B.d

theorem exit_product {vc : ℝ} {k : ℝ→ℝ} (g : B.CappedGround vc k) :
    let e := fun q => (k q)^2
    let h := fun q => rootH vc q (k q)
    Tendsto (fun q => (B.regular q).y (e q:ℝ) (B.a+B.d) * (B.robinScale h q:ℂ))
      atTop (𝓝 1) := by
  let e := fun q => (k q)^2
  let p := fun q => (k q:ℂ)
  let h := fun q => rootH vc q (k q)
  let N := fun q => (neumann B.finite q).v (e q:ℝ) B.d + (h q:ℂ)*(neumann B.finite q).y (e q:ℝ) B.d
  have hk : Tendsto p atTop (𝓝 (freq B.a:ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp g.near
  have he : Tendsto (fun q => (e q:ℂ)) atTop (𝓝 ((freq B.a:ℂ)^2)) := by simpa [p,e] using hk.pow 2
  have hA := ProfileEnergy.value_paths B.finite B.width_pos B.nonneg B.full he
  have hC := B.transfer_limit.largeC (freq B.a:ℂ) trivial p hk
  have hC' : Tendsto (fun q => (neumann B.finite q).v (e q:ℝ) B.d/(B.K q:ℂ)) atTop (𝓝 1) := by
    simpa [e,p,transfer,entries] using hC
  have hS := B.K_top.eventually_gt_atTop 0
  have hA0 q := zero_lt_one.trans_le ((positive_monotone B.finite B.nonneg q).1 B.d (right_mem_Icc.mpr B.width_pos.le))
  have hN : Tendsto (fun q => N q/(B.robinScale h q:ℂ)) atTop (𝓝 1) :=
    weighted_limit hS (Eventually.of_forall hA0) (g.decay.eventually_ge_atTop 0) hC' hA.1
  have hcos : Tendsto (fun q => -((Real.cos (k q*B.a):ℝ):ℂ)) atTop (𝓝 1) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_cos.tendsto _).comp (g.near.mul_const B.a))
    simpa only [Function.comp_def, freq_mul B.well_pos,Real.cos_pi,Complex.ofReal_neg,
      Complex.ofReal_one,neg_neg] using hc.neg
  have hh := hcos.div hN one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [g.mode,hN.eventually_ne one_ne_zero,hS] with q hq hN' hs
  have hk0 := hq.1
  have hd := B.real_transfer.det q (p q)
  obtain ⟨hy,hv⟩ := ProfileWall.regular_exit B.finite B.a B.width_pos.le q (e q:ℝ)
  have hrobin := hq.2.2.2.2.1
  change (B.regular q).v (e q:ℝ) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q:ℝ) (B.a+B.d)=0 at hrobin
  change (neumann B.finite q).y ((p q)^2) B.d*(dirichlet B.finite q).v ((p q)^2) B.d-
    (dirichlet B.finite q).y ((p q)^2) B.d*(neumann B.finite q).v ((p q)^2) B.d=1 at hd
  have ep : ((e q:ℝ):ℂ) = (p q)^2 := by simp [e,p]
  rw [← ep] at hd
  have hcos' := (real_well hk0.ne' B.a).2
  change wellD 0 B.a (e q:ℝ) = ((Real.cos (k q*B.a):ℝ):ℂ) at hcos'
  change -((Real.cos (k q*B.a):ℝ):ℂ)/(N q/(B.robinScale h q:ℂ)) = (B.regular q).y (e q:ℝ) (B.a+B.d)*(B.robinScale h q:ℂ)
  rw [← hcos']
  have hmul : N q*(B.regular q).y (e q:ℝ) (B.a+B.d) = -wellD 0 B.a (e q:ℝ) := by
    dsimp only [regular] at hrobin ⊢
    rw [hy,hv] at hrobin
    rw [hy]
    dsimp only [N]
    linear_combination (norm:=ring) (neumann B.finite q).y (e q:ℝ) B.d*hrobin -
      (wellD 0 B.a (e q:ℝ))*hd
  rw [← hmul]
  have hnon := div_ne_zero_iff.mp hN'
  change N q*_/(N q/(B.robinScale h q:ℂ))=_
  field_simp [hnon.1,hnon.2]

theorem raw_at_zero {vc : ℝ} {k : ℝ→ℝ} (g : B.CappedGround vc k) :
    let e := fun q => (k q)^2
    let h := fun q => rootH vc q (k q)
    Tendsto (fun q => B.rawCapOverlap e h q 0) atTop (𝓝 ((B.a:ℂ)/(freq B.a:ℂ)^2)) := by
  let e := fun q => (k q)^2
  let h := fun q => rootH vc q (k q)
  let b := B.a+B.d
  let N := fun q => (B.regular q).v 0 b+(h q:ℂ)*(B.regular q).y 0 b
  have hp : Tendsto (fun q => (e q:ℂ)) atTop (𝓝 ((freq B.a:ℂ)^2)) := by
    simpa only [e,Complex.ofReal_pow,Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (g.near.pow 2)
  have hpn : (freq B.a:ℂ)^2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr (freq_pos B.well_pos).ne')
  have hinv : Tendsto (fun q => ((h q:ℂ)^2)⁻¹) atTop (𝓝 0) := by
    have hv := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp g.decay)
    simpa [h,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hv
  obtain ⟨hy,hv⟩ := B.endpoint_paths (Z:=fun _ => (0:ℂ)) tendsto_const_nhds
  have hB : Tendsto (fun q => N q/(B.robinScale h q:ℂ)) atTop (𝓝 (B.a:ℂ)) := by
    have H := weighted_limit (B.K_top.eventually_gt_atTop 0) (Eventually.of_forall fun q =>
      zero_lt_one.trans_le ((positive_monotone B.finite B.nonneg q).1 B.d (right_mem_Icc.mpr B.width_pos.le)))
      (g.decay.eventually_ge_atTop 0) hv hy
    simpa [well,N,robinScale,h,b] using H
  have hprod := B.exit_product g
  have hc := ((hp.mul hinv).const_add 1 |>.mul hprod |>.mul hB).div hp hpn
  simp only [mul_zero,add_zero,mul_one,one_mul] at hc
  apply hc.congr'
  filter_upwards [g.mode,B.K_top.eventually_gt_atTop 0] with q hq hK
  obtain ⟨hk,hh,_,_,hrobin,hexit⟩ := hq
  let T := B.regular q
  have H : CommonModes b (fun x => (ProfileWall.potential B.U B.a q x : ℂ)) 0 (e q:ℝ)
      (T.y 0) (T.v 0) (T.y (e q:ℝ)) (T.v (e q:ℝ)) := by
    refine ⟨(T.cy _).continuousOn,(T.cv _).continuousOn,(T.cy _).continuousOn,(T.cv _).continuousOn,
      ?_,?_,(ProfileWall.regular_wall B.finite B.well_pos q _).1,(ProfileWall.regular_wall B.finite B.well_pos q _).1⟩
    all_goals exact fun x _ => ⟨(T.dy _ x).mono Ioi_subset_Ici_self,(T.dv _ x).mono Ioi_subset_Ici_self⟩
  have hr : T.v (e q:ℝ) b= -(h q:ℂ)*T.y (e q:ℝ) b := by linear_combination hrobin
  have hn : (h q:ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hen : (e q:ℂ) ≠ 0 := by dsimp [e]; exact_mod_cast pow_ne_zero 2 hk.ne'
  have eq := full_pairing (add_pos B.well_pos B.width_pos).le H hr (by simpa using pow_ne_zero 2 hn)
  have hs : 0<B.robinScale h q := add_pos_of_pos_of_nonneg hK (mul_nonneg hh.le ((positive_monotone B.finite B.nonneg q).1 B.d (right_mem_Icc.mpr B.width_pos.le) |> zero_le_one.trans))
  change _ = B.rawCapOverlap e h q 0
  change _ = overlap b (0^2) (h q:ℂ) (T.y (0^2)) (T.v (0^2)) (T.y (e q:ℝ))
  rw [zero_pow (by decide : (2:ℕ)≠0)]
  rw [sub_zero,add_zero] at eq
  change (1+(e q:ℂ)*((h q:ℂ)^2)⁻¹)*(T.y (e q:ℝ) b*(B.robinScale h q:ℂ))*
    (N q/(B.robinScale h q:ℂ))/(e q:ℂ)=_
  dsimp only [N]
  change (1+(e q:ℂ)*((h q:ℂ)^2)⁻¹)*(T.y (e q:ℝ) b*(B.robinScale h q:ℂ))*
    ((T.v 0 b+(h q:ℂ)*T.y 0 b)/(B.robinScale h q:ℂ))/(e q:ℂ)=_
  calc
    _ = (((h q:ℂ)^2+(e q:ℂ))*T.y (e q:ℝ) b*((h q:ℂ)*T.y 0 b+T.v 0 b))/
        ((e q:ℂ)*(h q:ℂ)^2) := by
      let L : ℂ := (B.robinScale h q:ℂ)
      have hL : L≠0 := ofReal_ne_zero.mpr hs.ne'
      change (1+(e q:ℂ)*((h q:ℂ)^2)⁻¹)*(T.y (e q:ℝ) b*L)*
        ((T.v 0 b+(h q:ℂ)*T.y 0 b)/L)/(e q:ℂ)=_
      field_simp [hn,hen,hL]; ring
    _ = _ := by
      apply (div_eq_iff (mul_ne_zero hen (pow_ne_zero _ hn))).mpr
      rw [mul_comm _ ((e q:ℂ)*(h q:ℂ)^2)]
      exact eq.symm

/-- Positive constant relating the leading long-time amplitude to the
resonance width for normalized capped and boxed ground preparations. -/
def tailWidthConstant : ℝ :=
  (B.endpointWeight*(2/scale B.a))/(B.a^2*(4*(freq B.a)^3/B.a))

theorem tailWidthConstant_pos : 0<B.tailWidthConstant := by
  have ha := B.well_pos
  have hp := freq_pos ha
  have hs := scale_pos ha
  have ht : 0<B.endpointWeight := div_pos (size_zero_pos ha)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
  dsimp only [tailWidthConstant]; positivity

/-- The pole norm converges to one; the threshold coefficient divided by
the true width has a positive limit independent of the profile and cap. -/
theorem capped_prefactors {vc : ℝ} (hvc : 0<vc) {P : ℝ→ℂ} {k : ℝ→ℝ}
    (hP : B.GroundPole P) (g : B.CappedGround vc k) :
    let e := fun q => (k q)^2
    let h := fun q => rootH vc q (k q)
    let J := B.capSource e h
    Tendsto (fun q => ‖J q 0‖) atTop (𝓝 (2/scale B.a)) ∧
    Tendsto (fun q => ‖J q (P q)‖) atTop (𝓝 (1/scale B.a)) ∧
    Tendsto (B.poleNorm P J) atTop (𝓝 1) ∧
    Tendsto (fun q => B.tailNorm J q/Gamma P q) atTop (𝓝 B.tailWidthConstant) := by
  let e := fun q => (k q)^2
  let h := fun q => rootH vc q (k q)
  let J := B.capSource e h
  let f := freq B.a
  let s := scale B.a
  have ha := B.well_pos
  have hf : 0<f := freq_pos ha
  have hs : 0<s := scale_pos ha
  have ss : s^2 = f^2*(2/B.a) := by dsimp [s,f,scale]; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hm : Tendsto (fun q => Real.sqrt (B.capMass e h q)) atTop (𝓝 (1/s)) := by
    simpa only [Function.comp_def,Real.sqrt_sq (one_div_pos.mpr (scale_pos B.well_pos)).le] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (B.physical_cap_mass_limit hvc g)
  have hraw := (B.raw_at_zero g).norm
  have hraw' : Tendsto (fun q => ‖B.rawCapOverlap e h q 0‖) atTop (𝓝 (B.a/f^2)) := by
    simpa only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos (freq_pos B.well_pos)] using hraw
  have hJ0 : Tendsto (fun q => ‖J q 0‖) atTop (𝓝 (2/s)) := by
    have H := hraw'.div hm (one_div_pos.mpr hs).ne'
    have C : (B.a/f^2)/(1/s) = 2/s := by
      field_simp [hf.ne',hs.ne']
      have ss' := (eq_div_iff ha.ne').mp (show s^2 = f^2*2/B.a by rw [ss]; ring)
      nlinarith
    rw [C] at H
    simpa only [Pi.div_def,J,capSource,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)] using H
  have he : Tendsto (fun q => (e q:ℂ)) atTop (𝓝 ((freq B.a:ℂ)^2)) := by
    simpa only [e,Complex.ofReal_pow,Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (g.near.pow 2)
  have H := B.normalized_cap_ratio (e:=e) (h:=h) hP he g.decay (Eventually.of_forall fun q => sq_nonneg _)
    (g.mode.mono fun _ H => H.2.2.2.2.1) (g.mode.mono fun _ H => H.2.2.2.2.2)
  have hJp : Tendsto (fun q => ‖J q (P q)‖) atTop (𝓝 (1/s)) := by
    have H' := H.mul hJ0
    rw [show (1/2:ℝ)*(2/s)=1/s by ring] at H'
    apply H'.congr'
    filter_upwards [hJ0.eventually_ne (div_pos (by norm_num : (0:ℝ)<2) hs).ne'] with q hq
    exact div_mul_cancel₀ _ hq
  refine ⟨hJ0,hJp,?_,?_⟩
  · have hh := (B.pole_weight_limit hP).mul hJp
    change Tendsto _ _ (𝓝 (s*(1/s))) at hh
    simpa [poleNorm, J, e, h, hs.ne'] using! hh
  · have hden : B.a^2*(4*(freq B.a)^3/B.a)≠0 := by
      have := freq_pos ha
      positivity
    have hh := (hJ0.const_mul B.endpointWeight).div ((B.threshold_wall_limit.pow 2).mul hP.width) hden
    apply hh.congr'
    filter_upwards [B.K_top.eventually_gt_atTop 0] with q hk
    change (B.endpointWeight*‖J q 0‖)/((B.Fzero q/B.K q)^2*(B.K q^2*Gamma P q))=
      (B.endpointWeight*‖J q 0‖/(B.Fzero q)^2)/Gamma P q
    have den : (B.Fzero q/B.K q)^2*(B.K q^2*Gamma P q)=B.Fzero q^2*Gamma P q := by
      field_simp [hk.ne']
    rw [den,div_div]

end ABCFormal.ProfileModel.Barrier
