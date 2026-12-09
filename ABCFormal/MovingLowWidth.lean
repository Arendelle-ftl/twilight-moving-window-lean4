import ABCFormal.ProfileIdentification
import ABCFormal.ProfileCap

/-! Widths of approximate Jost zeros on an arbitrary compact momentum scale. -/
noncomputable section
namespace ABCFormal.MovingLow
open Complex Metric Set Filter ProfileModel ProfilePole ProfileBox ProfileBasis ProfileTransfer
open scoped Topology ComplexConjugate
variable (B : Barrier)

private theorem reindexLimit {ι : Type*} {l : Filter ι} {Q : ι → ℝ} {P : ι → ℂ}
    {p v : ℂ} {F : ℝ → ℂ → ℂ} (h : PathLimit univ B.K F v)
    (hq : Tendsto Q l atTop) (hp : Tendsto P l (𝓝 p)) :
    Tendsto (fun j => F (Q j) (P j)/(B.K (Q j):ℂ)) l (𝓝 v) := by
  have hpair : Tendsto (fun j => (Q j, P j)) l (atTop ×ˢ 𝓝 p) := hq.prodMk hp
  have hjoint := pathwise_joint_limit (p := p) (z := v)
    (F := fun q k => F q k / (B.K q : ℂ)) (h p (mem_univ p))
  exact hjoint.comp (f := fun j => (Q j, P j)) hpair

theorem jost_path_limit {ι : Type*} {l : Filter ι} {Q : ι → ℝ} {P : ι → ℂ}
    {p : ℂ} (hq : Tendsto Q l atTop) (hp : Tendsto P l (𝓝 p)) :
    Tendsto (fun j => B.jost (Q j) (P j)/(B.K (Q j):ℂ)) l (𝓝 (mode p B.a)) := by
  have hM := (mode_joint.tendsto _).comp (hp.prodMk_nhds (tendsto_const_nhds (x:=B.a)))
  have hC := (continuous_cos.tendsto _).comp (hp.mul_const (B.a:ℂ))
  have hA := reindexLimit B B.transfer_limit.smallA hq hp
  have hB := reindexLimit B B.transfer_limit.smallB hq hp
  have hD := reindexLimit B B.transfer_limit.smallD hq hp
  have hT := reindexLimit B B.transfer_limit.largeC hq hp
  have H := ((hT.mul hM).add (hD.mul hC)).sub
    ((hp.const_mul I).mul ((hA.mul hM).add (hB.mul hC)))
  simp only [one_mul,zero_mul,add_zero,mul_zero,sub_zero] at H
  apply H.congr fun j => ?_
  simp only [Function.comp_apply,Barrier.jost,ProfileEndpoint.jost,ProfileEndpoint.exitD,
    ProfileEndpoint.exitY,ProfileEndpoint.mode_energy,ProfileEndpoint.cosine_energy,
    Barrier.transfer,entries]
  ring

private theorem scaled_wall (q : ℝ) {k : ℂ} (hk : k≠0) :
    ProfilePole.wall B.transfer B.a q k = k * B.jost q k := by
  have h := (B.jost_near q hk).eq_of_nhds
  change ProfilePole.wall B.transfer B.a q k/k = B.jost q k at h
  exact (div_eq_iff hk).mp h |>.trans (mul_comm ..)

private theorem inhomogeneous (q : ℝ) (k : ℂ) :
    (I*k*B.transfer.A q k - B.transfer.C q k)*value B.transfer B.a q k =
      wellD B.a k - B.transfer.A q k * ProfilePole.wall B.transfer B.a q k := by
  unfold ProfilePole.wall ProfilePole.slope value
  linear_combination (norm := ring) (wellD B.a k)*(B.real_transfer.det q k)

private theorem reflection (q : ℝ) (k : ℂ) :
    ProfilePole.wall B.transfer B.a q (conj k) =
      conj (ProfilePole.wall B.transfer B.a q k) -
      2*I*conj k*conj (value B.transfer B.a q k) := by
  simp [ProfilePole.wall,value,ProfilePole.slope,wellV,wellD,B.real_transfer.realA,B.real_transfer.realB,
    B.real_transfer.realC,B.real_transfer.realD,← Complex.sin_conj,← Complex.cos_conj]; ring

/-- If K times the Jost function tends to zero at moving real-limit momenta, the
limit is a nonzero free Dirichlet frequency, and its energy width is fixed.
The sign of the frequency is retained. -/
theorem approximate_width {ι : Type*} {l : Filter ι} [l.NeBot] {Q : ι → ℝ} {P : ι → ℂ}
    {p : ℝ} (hq : Tendsto Q l atTop) (hp : Tendsto P l (𝓝 (p:ℂ)))
    (hzero : Tendsto (fun j => (B.K (Q j):ℂ)*B.jost (Q j) (P j)) l (𝓝 0)) :
    p≠0 ∧ Real.sin (p*B.a)=0 ∧
    Tendsto (fun j => B.K (Q j)^2 * (-2*((P j)^2).im)) l (𝓝 (4*p^3/B.a)) := by
  let K := fun j => B.K (Q j)
  let W := fun j k => ProfilePole.wall B.transfer B.a (Q j) k
  let Y := fun j => value B.transfer B.a (Q j) (P j)
  let C : ℂ := cos ((p:ℂ)*(B.a:ℂ))
  have hKt : Tendsto K l atTop := B.K_top.comp hq
  have hKn := hKt.eventually_gt_atTop 0
  have hInv : Tendsto (fun j => (K j:ℂ)⁻¹) l (𝓝 0) := by
    simpa [Function.comp_def] using
      continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hKt)
  have hj : Tendsto (fun j => B.jost (Q j) (P j)/(K j:ℂ)) l (𝓝 0) := by
    have hh := hzero.mul (hInv.pow 2)
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [hKn] with j hj
    change (K j:ℂ)*_ * _ = _
    field_simp [ofReal_ne_zero.mpr hj.ne']
  have hmode := tendsto_nhds_unique (jost_path_limit B hq hp) hj
  have hn : p≠0 := fun h => by
    rw [h,ofReal_zero,mode_zero] at hmode
    exact B.well_pos.ne' (ofReal_eq_zero.mp hmode)
  have hpc := ofReal_ne_zero.mpr hn
  rw [mode_eq hpc] at hmode
  have hs : sin ((p:ℂ)*(B.a:ℂ))=0 := (div_eq_zero_iff.mp hmode).resolve_right hpc
  have hr : Real.sin (p*B.a)=0 := by exact_mod_cast hs
  have hcn : C≠0 := by rcases Complex.sin_eq_zero_iff_cos_eq.mp hs with h|h <;> simp [C,h]
  have hccon : conj C=C := by simp [C,← Complex.cos_conj]
  refine ⟨hn,hr,?_⟩
  have hW : Tendsto (fun j => (K j:ℂ)*W j (P j)) l (𝓝 0) := by
    apply (show Tendsto _ l (𝓝 (0:ℂ)) by simpa using hp.mul hzero).congr'
    filter_upwards [hp.eventually_ne hpc] with j hj
    dsimp [W,K]; rw [scaled_wall B _ hj]; ring
  have hA := reindexLimit B B.transfer_limit.smallA hq hp
  have hC := reindexLimit B B.transfer_limit.largeC hq hp
  have hb := ((hp.const_mul I).mul hA).sub hC
  simp only [mul_zero,zero_sub] at hb
  have hd := hp.mul ((continuous_cos.tendsto _).comp (hp.mul_const (B.a:ℂ)))
  change Tendsto (fun j => wellD B.a (P j)) l (𝓝 ((p:ℂ)*C)) at hd
  have hy : Tendsto (fun j => (K j:ℂ)*Y j) l (𝓝 (-((p:ℂ)*C))) := by
    have hh := (hd.sub (hA.mul hW)).div hb (neg_ne_zero.mpr one_ne_zero)
    simp only [zero_mul,sub_zero,div_neg,div_one] at hh
    apply hh.congr'
    filter_upwards [hKn,hb.eventually_ne (neg_ne_zero.mpr one_ne_zero)] with j hk hb'
    apply (div_eq_iff hb').mpr
    have hid := inhomogeneous B (Q j) (P j)
    change _ = (K j:ℂ)*Y j*(I*P j*(B.transfer.A (Q j) (P j)/(K j:ℂ))-
      B.transfer.C (Q j) (P j)/(K j:ℂ))
    change wellD B.a (P j)-(B.transfer.A (Q j) (P j)/(K j:ℂ))*((K j:ℂ)*W j (P j)) = _
    calc
      _ = (I*P j*B.transfer.A (Q j) (P j)-B.transfer.C (Q j) (P j))*Y j := by
        rw [show B.transfer.A (Q j) (P j)/(K j:ℂ)*((K j:ℂ)*W j (P j)) =
          B.transfer.A (Q j) (P j)*W j (P j) by field_simp [ofReal_ne_zero.mpr hk.ne'] ]
        exact hid.symm
      _ = _ := by field_simp [ofReal_ne_zero.mpr hk.ne']
  let Z := fun j => conj (P j)
  have hz : Tendsto Z l (𝓝 (p:ℂ)) := by
    simpa only [Z, Function.comp_def, Complex.conj_ofReal] using (continuous_conj.tendsto _).comp hp
  have hy' := (continuous_conj.tendsto _).comp hy
  change Tendsto (fun j => conj ((K j:ℂ)*Y j)) l (𝓝 (conj (-((p:ℂ)*C)))) at hy'
  simp only [map_neg,map_mul,conj_ofReal,hccon] at hy'
  have hw' := (continuous_conj.tendsto _).comp hW
  change Tendsto (fun j => conj ((K j:ℂ)*W j (P j))) l (𝓝 (conj 0)) at hw'
  simp only [map_mul,conj_ofReal,map_zero] at hw'
  have hnum : Tendsto (fun j => (K j:ℂ)*(W j (Z j)-W j (P j))) l (𝓝 (2*I*(p:ℂ)^2*C)) := by
    have hh := (hw'.sub ((hz.const_mul (2*I)).mul hy')).sub hW
    convert hh.congr (f₂:=fun j => (K j:ℂ)*(W j (Z j)-W j (P j))) ?_ using 1
    · congr 1; ring
    · intro j
      dsimp [W,Y,Z]; rw [reflection]; ring
  have hnc : 2*I*(p:ℂ)^2*C≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
    (pow_ne_zero _ hpc)) hcn
  have hneq : ∀ᶠ j in l, Z j≠P j := (hnum.eventually_ne hnc).mono fun j hj h =>
    hj (by rw [h,sub_self,mul_zero])
  let F := fun j => normalizedWall B.transfer B.K B.a (Q j)
  have huni : TendstoLocallyUniformlyOn F (wellV B.a) l univ := by
    intro s hs x hx
    obtain ⟨t,ht,h⟩ := normalizedWall_uniform isOpen_univ B.transfer_limit B.a s hs x hx
    exact ⟨t,ht,hq.eventually h⟩
  have hhol : ∀ᶠ j in l, DifferentiableOn ℂ (F j) univ :=
    Eventually.of_forall fun j => (normalizedWall_diff (neumann B.finite) (dirichlet B.finite)
      B.d B.a B.K (Q j)).differentiableOn
  have hder : HasDerivAt (wellV B.a) (C*(B.a:ℂ)) (p:ℂ) := by
    change HasDerivAt (fun z : ℂ => sin (z * (B.a:ℂ))) _ _
    simpa [C] using ((hasDerivAt_id (p:ℂ)).mul_const (B.a:ℂ)).csin
  have hsec := ProfileCap.moving_divided_difference isOpen_univ (mem_univ (p:ℂ))
    huni hhol hp hz hneq
  rw [hder.deriv] at hsec
  have hac := ofReal_ne_zero.mpr B.well_pos.ne'
  have hdiv := hnum.div hsec (mul_ne_zero hcn hac)
  have hdisp : Tendsto (fun j => (K j:ℂ)^2*(Z j-P j)) l (𝓝 (2*I*(p:ℂ)^2/(B.a:ℂ))) := by
    convert hdiv.congr' (f₂:=fun j => (K j:ℂ)^2*(Z j-P j)) ?_ using 1
    · congr 1; field_simp
    · filter_upwards [hKn,hneq,hsec.eventually_ne (mul_ne_zero hcn hac)] with j hk hn hs'
      apply (div_eq_iff hs').mpr
      change (K j:ℂ)*(W j (Z j)-W j (P j)) = (K j:ℂ)^2*(Z j-P j)*
        ((W j (Z j)/(K j:ℂ)-W j (P j)/(K j:ℂ))/(Z j-P j))
      field_simp [ofReal_ne_zero.mpr hk.ne',sub_ne_zero.mpr hn]
  have hi := (continuous_im.tendsto _).comp hdisp
  change Tendsto (fun j => (((K j:ℂ)^2)*(conj (P j)-P j)).im) l
    (𝓝 ((2*I*(p:ℂ)^2/(B.a:ℂ)).im)) at hi
  have hconst : (2*I*(p:ℂ)^2/(B.a:ℂ)).im = 2*p^2/B.a := by
    rw [← Complex.ofReal_pow,show (2:ℂ)*I*(↑(p^2):ℂ)/(B.a:ℂ)=I*((2*p^2/B.a:ℝ):ℂ) by push_cast; ring,
      Complex.I_mul_im,Complex.ofReal_re]
  rw [hconst] at hi
  simp only [← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.sub_im,Complex.conj_im] at hi
  have hre : Tendsto (fun j => (P j).re) l (𝓝 p) := (continuous_re.tendsto _).comp hp
  convert (hi.mul (hre.const_mul 2)).congr (f₂:=fun j => K j^2*(-2*((P j)^2).im)) ?_ using 1
  · congr 1; ring
  · intro j; simp only [pow_two,Complex.mul_im]; ring

end ABCFormal.MovingLow
