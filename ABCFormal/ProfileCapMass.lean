import ABCFormal.ProfilePoleCapGround
import ABCFormal.ProfileBox

/-! The unnormalized positive cap mode is launched from the wall with slope
one. Its mass in the whole barrier tends to zero uniformly in space, also
when the fixed shape vanishes to infinite order at an endpoint. -/
noncomputable section
namespace ABCFormal.ProfileCapMass
open Set Filter Real MeasureTheory ProfileTransfer ProfilePoleCap
open scoped Topology Interval

private theorem variation {n dn s ds : ℝ→ℝ} {d : ℝ} (cn : Continuous n) (cs : Continuous s)
    (yn : ∀ x∈Ioo 0 d, HasDerivWithinAt n (dn x) (Ioi x) x)
    (ys : ∀ x∈Ioo 0 d, HasDerivWithinAt s (ds x) (Ioi x) x)
    (W : ∀ x∈Icc 0 d, n x*ds x-s x*dn x=1)
    (hn : ∀ x∈Icc 0 d, 0<n x) {x : ℝ} (hx : x∈Icc 0 d) (A B : ℝ) :
    n x*A+s x*B = (n x/n d)*(n d*A+s d*B)-B*(∫ t in x..d, n x/(n t)^2) := by
  have hsub : Icc x d ⊆ Icc 0 d := Icc_subset_Icc hx.1 le_rfl
  have hop : Ioo x d ⊆ Ioo 0 d := Ioo_subset_Ioo hx.1 le_rfl
  have ci := cs.continuousOn.div cn.continuousOn (fun t ht => (hn t (hsub ht)).ne')
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f:=fun y => s y/n y) (f':=fun y => 1/(n y)^2) hx.2 ci
    (fun t ht => ((ys t (hop ht)).div (yn t (hop ht)) (hn t (hsub (Ioo_subset_Icc_self ht))).ne').congr_deriv
      (by rw [mul_comm (ds t),W t (hsub (Ioo_subset_Icc_self ht))]))
    ((continuousOn_const.div (cn.pow 2).continuousOn (fun t ht =>
      pow_ne_zero _ (hn t (hsub ht)).ne')).intervalIntegrable_of_Icc hx.2)
  have heq : (∫ t in x..d, n x/(n t)^2) = n x*(s d/n d-s x/n x) := by
    rw [← hi, ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro t _; ring
  rw [heq]
  field_simp [(hn x hx).ne',(hn d (right_mem_Icc.mpr (hx.1.trans hx.2))).ne']; ring

private theorem variation_bound {n c f : ℝ→ℝ} {D x B : ℝ} (hx : x∈Icc 0 D)
    (cn : Continuous n) (cc : Continuous c) (hc : ∀ t∈Icc 0 D, 1≤c t)
    (hm : MonotoneOn c (Icc 0 D)) (hcomp : ∀ t∈Icc 0 D, c t/2 ≤ n t ∧ n t ≤ 2*c t)
    (hB : |B|≤1)
    (hvar : f x = (n x/n D)*f D-B*(∫ t in x..D, n x/(n t)^2)) :
    |f x| ≤ 4*|f D|+8*(∫ t in (0:ℝ)..D, (c t)⁻¹) := by
  have hD : 0≤D := hx.1.trans hx.2
  have hsub : Icc x D ⊆ Icc 0 D := Icc_subset_Icc hx.1 le_rfl
  have cp (t : ℝ) (ht : t∈Icc 0 D) : 0<c t := zero_lt_one.trans_le (hc t ht)
  have np (t : ℝ) (ht : t∈Icc 0 D) : 0<n t := (half_pos (cp t ht)).trans_le (hcomp t ht).1
  have hd := right_mem_Icc.mpr hD
  have hr : n x/n D ≤ 4 := by
    rw [div_le_iff₀ (np D hd)]
    linarith [(hcomp x hx).2,(hcomp D hd).1,hm hx hd hx.2]
  have ik : ContinuousOn (fun t => n x/(n t)^2) (Icc x D) :=
    continuousOn_const.div (g := fun t => n t ^ 2) (cn.pow 2).continuousOn
      (fun t ht => pow_ne_zero 2 (np t (hsub ht)).ne')
  have ic : ContinuousOn (fun t => (c t)⁻¹) (Icc 0 D) :=
    cc.continuousOn.inv₀ (fun t ht => (cp t ht).ne')
  have hk : ∀ t∈Icc x D, n x/(n t)^2 ≤ 8*(c t)⁻¹ := by
    intro t ht
    have nt := np t (hsub ht)
    have ct := cp t (hsub ht)
    have hx' := ((hcomp x hx).2).trans (mul_le_mul_of_nonneg_left (hm hx (hsub ht) ht.1) (by norm_num))
    rw [←div_eq_mul_inv,div_le_div_iff₀ (sq_pos_of_pos nt) ct]
    have hs : (c t)^2 ≤ (2*n t)^2 := (sq_le_sq₀ ct.le (by positivity)).mpr (by linarith [(hcomp t (hsub ht)).1])
    linarith [mul_le_mul_of_nonneg_right hx' ct.le,show (2*n t)^2=4*(n t)^2 by ring,
      show 2*c t*c t=2*(c t)^2 by ring]
  have hI := intervalIntegral.integral_mono_on (μ:=volume) hx.2 (ik.intervalIntegrable_of_Icc hx.2)
    (((ic.mono hsub).intervalIntegrable_of_Icc hx.2).const_mul 8) hk
  rw [intervalIntegral.integral_const_mul] at hI
  have ih := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((ic.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    ((ic.mono hsub).intervalIntegrable_of_Icc hx.2)
  have h0 := intervalIntegral.integral_nonneg (μ:=volume) hx.1 (f:=fun t => (c t)⁻¹)
    (fun t ht => (inv_pos.mpr (cp t ⟨ht.1,ht.2.trans hx.2⟩)).le)
  have hpos := intervalIntegral.integral_nonneg (μ:=volume) hx.2 (f:=fun t => n x/(n t)^2)
    (fun t _ => div_nonneg (np x hx).le (sq_nonneg _))
  calc
    |f x| ≤ |(n x/n D)*f D| + |B*(∫ t in x..D, n x/(n t)^2)| := hvar ▸ abs_sub _ _
    _ = (n x/n D)*|f D|+|B| *(∫ t in x..D, n x/(n t)^2) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg (np x hx).le (np D hd).le),abs_of_nonneg hpos]
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_right hr (abs_nonneg (f D))
      have h2 := mul_le_mul_of_nonneg_right hB hpos
      linarith

variable {U : ℝ→ℝ} (H : FiniteProfile U) {d : ℝ} (hd : 0<d)
variable (hU : ∀ x∈Icc 0 d, 0≤U x)
variable (mass : ∀ x y, 0≤x → x<y → y≤d → 0<∫ t in x..y, U t)
include hd hU mass

theorem inverse_integral :
    Tendsto (fun q => ∫ t in (0:ℝ)..d, (c H q t)⁻¹) atTop (𝓝 0) := by
  have hh := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (l:=atTop) (a:=0) (b:=d) (f:=fun _ : ℝ => (0:ℝ))
    (F:=fun q u => (c H q u)⁻¹) (fun _ => (1:ℝ))
    (.of_forall fun q => (continuous_c H q).measurable.inv.aestronglyMeasurable)
    (.of_forall fun q => ae_of_all _ fun t ht => by
      rw [uIoc_of_le hd.le] at ht
      have ht' := (positive_monotone H hU q).1 t (Ioc_subset_Icc_self ht)
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ht'))]
      exact inv_le_one_of_one_le₀ ht')
    intervalIntegrable_const
    (ae_of_all _ fun t ht => by
      rw [uIoc_of_le hd.le] at ht
      simpa [c_zero] using ratio_tendsto H hU mass (s:=0) le_rfl ht.1 ht.2)
  simpa using hh

/-- A uniformly vanishing envelope on the *whole* barrier for any bounded
branch satisfying the physical Robin condition. -/
theorem uniform_barrier {vc a k₀ : ℝ} {k : ℝ→ℝ} (hk0 : 0<k₀)
    (hk : Tendsto k atTop (𝓝 k₀)) (hRobin : ∀ᶠ q in atTop,
      capSlope H a q (k q) d+rootH vc q (k q)*capValue H a q (k q) d=0) :
    ∃ g : ℝ→ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ q in atTop, ∀ x∈Icc 0 d, |capValue H a q (k q) x| ≤ g q := by
  let F := fun q x => capValue H a q (k q) x
  let N := fun q => leftN H d vc q (k q)
  let b := k₀+1
  have hb : 0<b := by dsimp [b]; linarith
  have hr : ∀ᶠ q in atTop, k q∈Icc 0 b :=
    ((hk.eventually (Ioi_mem_nhds hk0)).mono (fun _ ht => le_of_lt ht)).and (hk.eventually_le_const (lt_add_one k₀))
  have hg := uniform_neumann_positive H hd hU mass (b := b)
  have htop : Tendsto N atTop atTop := by
    have hv := (ProfilePropagation.slope_atTop H hd hU mass).atTop_div_const (by norm_num : (0:ℝ)<2)
    apply tendsto_atTop_mono' _ _ hv
    filter_upwards [hr,hg] with q hq hu
    obtain ⟨hp,hv⟩ := hu (k q) hq
    change _≤dn H q (k q) d+rootH vc q (k q)*n H q (k q) d
    exact hv.le.trans (le_add_of_nonneg_right (mul_nonneg (sqrt_nonneg _)
      ((show (0:ℝ)<1/2 by norm_num).trans (hp d (right_mem_Icc.mpr hd.le))).le))
  have hident : ∀ᶠ q in atTop, N q*F q d = -cos (k q*a) := by
    filter_upwards [hRobin] with q hq
    let p := k q
    let R := rootH vc q p
    let A := sin (p*a)/p
    let B := cos (p*a)
    have hdet := real_det H q p hd.le
    change dn H q p d*A+ds H q p d*B+R*(n H q p d*A+s H q p d*B)=0 at hq
    change (dn H q p d+R*n H q p d)*(n H q p d*A+s H q p d*B) = -B
    linear_combination (n H q p d)*hq - B*hdet
  have hexit : Tendsto (fun q => |F q d|) atTop (𝓝 0) := by
    apply squeeze_zero' (g:=fun q => 1/N q) (.of_forall (fun _ => abs_nonneg _)) _
      (tendsto_const_nhds.div_atTop htop)
    filter_upwards [htop.eventually_gt_atTop 0,hident] with q hN hh
    have hA := congrArg abs hh
    rw [abs_mul,abs_of_pos hN,abs_neg] at hA
    rw [le_div_iff₀ hN,mul_comm,hA]
    exact abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
  let I := fun q => ∫ t in (0:ℝ)..d, (c H q t)⁻¹
  let g := fun q => 4*|F q d|+8*I q
  have hg0 : Tendsto g atTop (𝓝 0) := by
    simpa [g,I] using (hexit.const_mul 4).add ((inverse_integral H hd hU mass).const_mul 8)
  refine ⟨g,hg0,?_⟩
  have hp q x (hx : x∈Icc 0 d) := zero_lt_one.trans_le ((positive_monotone H hU q).1 x hx)
  have hu := ProfileEnergy.uniform_energy hd.le (ProfilePropagation.neumann_pair (D:=d) H)
    hp (fun q => (positive_monotone H hU q).2.2.1)
    (fun _ hu _ ht hut => ratio_tendsto H hU mass hu.1 hut ht.2) (b^2) (1/2) (by norm_num)
  filter_upwards [hr,hu] with q hq hcomp
  let p := k q
  have hn : Continuous (n H q p) := Complex.continuous_re.comp ((neumann H q).cy _)
  have hs : Continuous (s H q p) := Complex.continuous_re.comp ((ProfileBasis.dirichlet H q).cy _)
  have hn' (x : ℝ) (_ : x∈Ioo 0 d) : HasDerivWithinAt (n H q p) (dn H q p x) (Ioi x) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x (((neumann H q).dy _ x).mono Ioi_subset_Ici_self)
  have hs' (x : ℝ) (_ : x∈Ioo 0 d) : HasDerivWithinAt (s H q p) (ds H q p x) (Ioi x) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x (((ProfileBasis.dirichlet H q).dy _ x).mono Ioi_subset_Ici_self)
  have hpn : ‖(p:ℂ)^2‖≤b^2 := by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq.1]
    exact pow_le_pow_left₀ hq.1 hq.2 2
  have hc (t : ℝ) (ht : t∈Icc 0 d) : c H q t/2 ≤ n H q p t ∧ n H q p t ≤ 2*c H q t := by
    have hh := (hcomp ((p:ℂ)^2) hpn t ht).1
    change ‖(neumann H q).y ((p:ℂ)^2) t/(c H q t:ℂ)-1‖ < 1/2 at hh
    rw [← (real_columns H q p ht.1).1,← Complex.ofReal_div,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt] at hh
    have h1 : 1/2 ≤ n H q p t/c H q t := by linarith [hh.1]
    have h2 : n H q p t/c H q t ≤ 2 := by linarith [hh.2]
    exact ⟨by linarith [(le_div_iff₀ (hp q t ht)).mp h1],(div_le_iff₀ (hp q t ht)).mp h2⟩
  intro x hx
  have hv := variation hn hs hn' hs' (fun _ ht => real_det H q p ht.1)
    (fun t ht => (half_pos (hp q t ht)).trans_le (hc t ht).1) hx (sin (p*a)/p) (cos (p*a))
  exact variation_bound hx hn (continuous_c H q) (positive_monotone H hU q).1
    (positive_monotone H hU q).2.2.1 hc
    (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩) (f:=F q) hv

end ABCFormal.ProfileCapMass
