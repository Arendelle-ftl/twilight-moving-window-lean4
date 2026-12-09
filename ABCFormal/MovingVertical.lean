import ABCFormal.MovingCapEnergy
import ABCFormal.MovingCutDef
import ABCFormal.MovingVerticalWatson

/-! Uniform moving-cut endpoint expansion for the boxed and complete cap
ground preparations. The assertion is uniform in every point in the well. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Complex Filter Set MeasureTheory ProfileTransfer ProfileBasis ProfileBox ProfileEndpoint ProfilePoleCap Square
open scoped Topology Interval
variable (B : ProfileModel.Barrier)

private def cutPoint (s : ℝ) : ℂ := ((-s:ℝ):ℂ)*I
private theorem cutPoint_cont : Continuous cutPoint :=
  (Complex.continuous_ofReal.comp continuous_neg).mul continuous_const

private theorem finiteThreshold_const_mul (A : ℝ→ℂ) (c : ℂ) (d t : ℝ) :
    finiteThreshold (fun s => c*A s) d t = c*finiteThreshold A d t := by
  unfold finiteThreshold
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y _
  simp only [Complex.real_smul]
  ring

theorem moving_delta_zero {ι : Type*} {l : Filter ι} {Q : ι→ℝ} {Z : ι→ℂ}
    (hq : Tendsto Q l atTop) (hz : Tendsto Z l (𝓝 0)) :
    Tendsto (fun i => delta (neumann B.finite (Q i)) (dirichlet B.finite (Q i)) B.a B.d (Z i) /
        (B.K (Q i):ℂ)^2) l (𝓝 ((B.a:ℂ)^2)) := by
  let C := fun q => c B.finite q B.d
  let y := fun q z => (B.regular q).y z (B.a+B.d)
  let v := fun q z => (B.regular q).v z (B.a+B.d)
  have hy := (pathwise_joint_limit (F:=fun q z => y q z/(C q:ℂ))
    (fun _ h => (B.endpoint_paths h).1)).comp (hq.prodMk hz)
  have hv := (pathwise_joint_limit (F:=fun q z => v q z/(B.K q:ℂ))
    (fun _ h => (B.endpoint_paths h).2)).comp (hq.prodMk hz)
  have hCK : Tendsto (fun i => (C (Q i):ℂ)/(B.K (Q i):ℂ)) l (𝓝 0) := by
    have H := (ProfileTerminal.terminal_inverse_impedance B.finite B.width_pos B.nonneg B.full).comp hq
    simpa only [C,Barrier.K,Function.comp_def,Complex.ofReal_div,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp H
  have H := (hv.pow 2).add (hz.mul ((hy.mul hCK).pow 2))
  simp only [mul_zero,zero_mul,add_zero,well_zero,Square.h,ite_true] at H
  apply H.congr'
  filter_upwards [hq.eventually (B.K_top.eventually_gt_atTop 0)] with i hK
  have hC : C (Q i)≠0 := (zero_lt_one.trans_le ((positive_monotone B.finite B.nonneg (Q i)).1 B.d
    (right_mem_Icc.mpr B.width_pos.le))).ne'
  dsimp only [Function.comp_apply,Prod.mk.eta,y,v,regular]
  obtain ⟨hy',hv'⟩ := ProfileWall.regular_exit B.finite B.a B.width_pos.le (Q i) (Z i)
  rw [hy',hv']
  unfold ProfileEndpoint.delta ProfileEndpoint.exitY ProfileEndpoint.exitD
  field_simp [Complex.ofReal_ne_zero.mpr hK.ne',Complex.ofReal_ne_zero.mpr hC]

private theorem density_zero {ι : Type*} {l : Filter ι} {Q : ι→ℝ} {Z : ι→ℂ} {X : ι→ℝ}
    {x : ℝ} {J : ℝ→ℂ→ℂ} {j : ℂ}
    (hq : Tendsto Q l atTop) (hz : Tendsto Z l (𝓝 0)) (hx : Tendsto X l (𝓝 x))
    (hJ : Tendsto (fun u => J (Q u) (Z u)) l (𝓝 j)) :
    Tendsto (fun u => (B.K (Q u):ℂ)^2 * sourceDensity
      (neumann B.finite (Q u)) (dirichlet B.finite (Q u)) B.a B.d (X u) (J (Q u)) (Z u))
      l (𝓝 ((x:ℂ)*j/((Real.pi:ℂ)*(B.a:ℂ)^2))) := by
  have hw := ((CapWave.well_joint 0).1.tendsto (0,x)).comp (hz.prodMk_nhds hx)
  have H := (hw.mul hJ).div ((B.moving_delta_zero hq hz).const_mul (Real.pi:ℂ))
    (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (pow_ne_zero _ (ofReal_ne_zero.mpr B.well_pos.ne')))
  simp only [well_zero,Square.h,ite_true] at H
  apply H.congr fun u => ?_
  dsimp only [Pi.div_apply, Function.comp_apply, sourceDensity]
  by_cases hk : B.K (Q u)=0
  · simp [hk]
  · field_simp [Complex.ofReal_ne_zero.mpr hk]

/-- Uniform endpoint estimate over all times past the lower edge of the
window, hence also on the full closed twilight window. -/
theorem moving_vertical_source {J : ℝ→ℂ→ℂ} {j : ℂ} {P : ℝ→ℂ} (hp : B.GroundPole P)
    (hJ : ∀ Z : ℝ→ℂ, Tendsto Z atTop (𝓝 0) → Tendsto (fun q => J q (Z q)) atTop (𝓝 j))
    (hhol : ∀ᶠ q in atTop, ∀ z : ℂ, 0≤z.re → AnalyticAt ℂ (J q) z) :
    let A := fun q x => sourceDensity (neumann B.finite q) (dirichlet B.finite q) B.a B.d x (J q)
    ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ x∈Icc 0 B.a, ∀ t : ℝ, 8*B.action q≤Gamma P q*t →
      ‖(B.K q:ℂ)^2*((t^(3/2:ℝ)) • movingCut A P q x t - fourierLead (A q x 0))‖<ε := by
  classical
  intro A ε hε
  by_contra hn
  have hb : ∃ᶠ q : ℝ in atTop, ∃ x∈Icc 0 B.a, ∃ t : ℝ, 8*B.action q≤Gamma P q*t ∧
      ε≤‖(B.K q:ℂ)^2*((t^(3/2:ℝ)) • movingCut A P q x t-fourierLead (A q x 0))‖ := by
    simpa only [Filter.Frequently,not_exists,not_and,not_le] using hn
  obtain ⟨Q,hQ,H⟩ := exists_seq_forall_of_frequently hb
  choose X hX T hT hbad using H
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq hX
  let q := Q ∘ φ
  let t := T ∘ φ
  let xpos := X ∘ φ
  let D := fun n => 2*Gamma P (q n)
  let b := (x:ℂ)*j/((Real.pi:ℂ)*(B.a:ℂ)^2)
  let A' := fun n s => (B.K (q n):ℂ)^2*(rootEnergy (-I)*A (q n) (xpos n) (cutPoint s))
  have hq : Tendsto q atTop atTop := hQ.comp hφ.tendsto_atTop
  have hγ : Tendsto (fun n => Gamma P (q n)) atTop (𝓝 0) := by
    have H := ((Complex.continuous_im.tendsto _).comp ((hp.near.comp hq).pow 2)).const_mul (-2:ℝ)
    simpa only [Gamma,Function.comp_apply,←Complex.ofReal_pow,Complex.ofReal_im,mul_zero] using H
  have hγp : ∀ᶠ n in atTop, 0<Gamma P (q n) := by
    obtain ⟨_,_,hw⟩ := hp.simple
    filter_upwards [hq.eventually hw] with n hn
    simp only [Gamma,pow_two,Complex.mul_im]
    nlinarith [mul_neg_of_pos_of_neg hn.2.1 hn.2.2.1]
  have hprod : Tendsto (fun n => Gamma P (q n)*t n) atTop atTop :=
    tendsto_atTop_mono (fun n => hT (φ n)) ((B.action_top.comp hq).const_mul_atTop (by norm_num : (0:ℝ)<8))
  have hdt : Tendsto (fun n => D n*t n) atTop atTop := by
    simpa only [D,mul_assoc] using hprod.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ hprod
    filter_upwards [hγ.eventually_lt_const zero_lt_one,hγp,hprod.eventually_gt_atTop 0] with n h1 h2 h3
    exact mul_le_of_le_one_left (le_of_lt ((mul_pos_iff_of_pos_left h2).mp h3)) h1.le
  have hD : Tendsto D atTop (𝓝 0) := by simpa only [D,mul_zero] using hγ.const_mul 2
  have coeff {ι : Type} {l : Filter ι} {Q' : ι→ℝ} {Z' : ι→ℂ} {X' : ι→ℝ}
      (hq' : Tendsto Q' l atTop) (hz' : Tendsto Z' l (𝓝 0)) (hx' : Tendsto X' l (𝓝 x)) :
      Tendsto (fun i => (B.K (Q' i):ℂ)^2*A (Q' i) (X' i) (Z' i)) l (𝓝 b) :=
    B.density_zero hq' hz' hx' ((pathwise_joint_limit hJ).comp (hq'.prodMk hz'))
  have hcp : cutPoint 0=0 := by simp [cutPoint]
  have hcp0 : Tendsto cutPoint (𝓝 0) (𝓝 0) := hcp ▸ cutPoint_cont.continuousAt.tendsto
  have hfst : Tendsto (Prod.fst : ℕ×ℝ→ℕ) (atTop ×ˢ 𝓝 (0:ℝ)) atTop := tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ×ℝ→ℝ) (atTop ×ˢ 𝓝 (0:ℝ)) (𝓝 0) := tendsto_snd
  have hx0 : Tendsto xpos atTop (𝓝 x) := hx
  have hc := coeff (ι:=ℕ×ℝ) (l:=atTop ×ˢ 𝓝 (0:ℝ)) (Q':=fun i => q i.1)
    (Z':=fun i => cutPoint i.2) (X':=fun i => xpos i.1) (hq.comp hfst) (hcp0.comp hsnd) (hx0.comp hfst)
  have ha : Tendsto (fun ns : ℕ×ℝ => A' ns.1 ns.2) (atTop ×ˢ 𝓝 0) (𝓝 (rootEnergy (-I)*b)) := by
    apply (hc.const_mul (rootEnergy (-I))).congr fun ns => ?_
    dsimp [A']; ring
  have hm : ∀ᶠ n in atTop, Measurable (A' n) := by
    filter_upwards [hq.eventually hhol] with n hn
    have hJc : Continuous (fun s => J (q n) (cutPoint s)) := continuous_iff_continuousAt.mpr fun s =>
      (hn _ (by simp [cutPoint])).continuousAt.comp cutPoint_cont.continuousAt
    have hd : Continuous (delta (neumann B.finite (q n)) (dirichlet B.finite (q n)) B.a B.d) :=
      continuous_iff_continuousAt.mpr fun _ => (ProfileEndpoint.delta_analytic ..).continuousAt
    have hw : Continuous (well 0 (xpos n)) := continuous_iff_continuousAt.mpr fun z =>
      (well_analytic 0 _ z).continuousAt
    exact measurable_const.mul (measurable_const.mul (((hw.comp cutPoint_cont).measurable.mul hJc.measurable).div
      (measurable_const.mul (hd.comp cutPoint_cont).measurable)))
  have hv := moving_finiteThreshold ha hD ht hdt hm
  have h0 := coeff hq (tendsto_const_nhds (x:=(0:ℂ))) hx
  have h := (hv.const_mul (-I)).sub (((tendsto_const_nhds (x:=(Real.sqrt Real.pi/2))).smul
    (h0.const_mul (rootEnergy (-I)))).const_mul (-I))
  rw [sub_self] at h
  have hsmall := Metric.tendsto_nhds.mp h ε hε
  obtain ⟨n,hn⟩ := hsmall.exists
  apply (not_lt_of_ge (hbad (φ n)))
  rw [dist_eq_norm,sub_zero] at hn
  convert hn using 2
  dsimp only [A',D,movingCut,cutPoint,fourierLead,q,t,xpos,Function.comp_apply]
  simp only [finiteThreshold_const_mul,Complex.real_smul]
  ring

theorem moving_vertical_box {P : ℝ→ℂ} (hp : B.GroundPole P) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ x∈Icc 0 B.a, ∀ t : ℝ, 8*B.action q≤Gamma P q*t →
      ‖(B.K q:ℂ)^2*(t^(3/2:ℝ) • movingCut B.multiplier P q x t - fourierLead (B.multiplier q x 0))‖<ε :=
  B.moving_vertical_source hp (J:=fun _ => projection B.a)
    (fun _ hz => (projection_analytic B.well_pos.le 0).continuousAt.tendsto.comp hz)
    (Eventually.of_forall fun _ z _ => projection_analytic B.well_pos.le z)

theorem moving_vertical_cap {P : ℝ→ℂ} (hp : B.GroundPole P) {vc : ℝ} (hvc : 0<vc)
    {k : ℝ→ℝ} (g : B.CappedGround vc k) :
    let A := B.capMultiplier (fun q => (k q)^2) (fun q => rootH vc q (k q))
    ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ x∈Icc 0 B.a, ∀ t : ℝ, 8*B.action q≤Gamma P q*t →
      ‖(B.K q:ℂ)^2*(t^(3/2:ℝ) • movingCut A P q x t - fourierLead (A q x 0))‖<ε :=
  B.moving_vertical_source (J:=B.capEnergy (fun q => (k q)^2) (fun q => rootH vc q (k q)))
    hp (fun _ hz => B.moving_capEnergy_path hvc g hz)
    (g.mode.mono fun q hq => (B.cap_energy_inputs (e:=fun r => (k r)^2)
      (h:=fun r => rootH vc r (k r)) (q:=q) hq.2.1 hq.2.2.2.2.1).1)

end ABCFormal.ProfileModel.Barrier
