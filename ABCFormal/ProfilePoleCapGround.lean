import ABCFormal.ProfilePoleCapModel
import ABCFormal.ProfileEnergyCap
import ABCFormal.ProfileCapWeighted

/-! A nodeless capped branch selected from the potential, including the
transmitted exit value and the exact energy-dependent Robin condition. -/
noncomputable section
namespace ABCFormal.ProfilePoleCap
open Set Filter Real Metric MeasureTheory ABCFormal.ProfileTransfer ABCFormal.ProfileBasis
open scoped Topology Interval

variable {U : ℝ → ℝ} (H : FiniteProfile U) {d a : ℝ} (hd : 0<d)
variable (hU : ∀ x ∈ Icc 0 d, 0≤U x)
variable (mass : ∀ u v : ℝ, 0≤u → u<v → v≤d → 0<∫ x in u..v, U x)
include hd hU mass

theorem robin_short (k vc : ℝ) :
    Tendsto (fun q => leftL H d vc q k / leftN H d vc q k) atTop (𝓝 0) := by
  let T := entries (neumann H) (dirichlet H) d
  let Z := fun _ : ℝ => (k:ℂ)
  have hT := ProfilePropagation.actual_asymptotic H hd hU mass (univ : Set ℂ)
  have hv := ProfileEnergy.value_paths H hd hU mass (Z:=fun _ => (k:ℂ)^2) tendsto_const_nhds
  have hK := (ProfilePropagation.slope_atTop H hd hU mass).eventually_gt_atTop 0
  have hA : ∀ᶠ q : ℝ in atTop, 0<c H q d := Eventually.of_forall
    (fun q => zero_lt_one.trans_le ((positive_monotone H hU q).1 d (right_mem_Icc.mpr hd.le)))
  have hh : ∀ᶠ q : ℝ in atTop, 0≤rootH vc q k := Eventually.of_forall (fun _ => Real.sqrt_nonneg _)
  have hN := ProfileCap.weighted_limit hK hA hh (hT.largeC _ (mem_univ _) Z tendsto_const_nhds) hv.1
  have hL := ProfileCap.weighted_limit hK hA hh (hT.smallD _ (mem_univ _) Z tendsto_const_nhds) hv.2
  have hlim := hL.div hN one_ne_zero
  rw [zero_div] at hlim
  have h := Complex.continuous_re.continuousAt.tendsto.comp hlim
  simp only [Complex.zero_re] at h
  apply h.congr'
  filter_upwards [hK,hA,hh] with q hk ha hh
  have hd₀ : v H q d + rootH vc q k*c H q d≠0 := (add_pos_of_pos_of_nonneg hk (mul_nonneg hh ha.le)).ne'
  obtain ⟨hn,hv,hs,hj⟩ := real_columns H q k hd.le
  dsimp only [Function.comp_apply,Pi.div_apply,Z,entries, leftL,leftN]
  rw [← hn,← hv,← hs,← hj,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,
    ← Complex.ofReal_add,← Complex.ofReal_div,← Complex.ofReal_div,← Complex.ofReal_div,Complex.ofReal_re]
  exact div_div_div_cancel_right₀ hd₀ _ _

def capValue (a : ℝ) (q k x : ℝ) := n H q k x*(Real.sin (k*a)/k) + s H q k x*Real.cos (k*a)
def capSlope (a : ℝ) (q k x : ℝ) := dn H q k x*(Real.sin (k*a)/k) + ds H q k x*Real.cos (k*a)

omit hd hU mass in
theorem rootH_top {k : ℝ → ℝ} {p : ℝ} (vc : ℝ) (hvc : 0<vc)
    (hk : Tendsto k atTop (𝓝 p)) : Tendsto (fun q => rootH vc q (k q)) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro M
  have hc : Tendsto (fun q : ℝ => q^2*vc) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0)).atTop_mul_const hvc
  filter_upwards [hc.eventually_ge_atTop (M^2+p^2+1),
    (hk.pow 2).eventually_le_const (show p^2<p^2+1 by linarith)] with q hq hq'
  change M≤Real.sqrt _
  rcases le_or_gt M 0 with hm|hm
  · exact hm.trans (Real.sqrt_nonneg _)
  · exact Real.le_sqrt_of_sq_le (by linarith)

/-- Positive nodeless bound modes. The barrier mode is launched with the
physical regular well data sin(k a)/k, cos(k a); it is analytically joined
at the right to value(d) exp(-sqrt(q²vc−k²) x). -/
theorem actual_ground (ha : 0<a) (vc : ℝ) (hvc : 0<vc) :
    ∃ k : ℝ → ℝ, Tendsto k atTop (𝓝 (π/a)) ∧ Tendsto (fun q => rootH vc q (k q)) atTop atTop ∧
      ∀ᶠ q in atTop,
        k q∈Ioo ((π/a)/2) (π/a) ∧ capWall a (leftL H d vc) (leftN H d vc) q (k q)=0 ∧
        0<rootH vc q (k q) ∧ (rootH vc q (k q))^2 + (k q)^2 = q^2*vc ∧
        (∀ x∈Ioc 0 a, 0<Real.sin (k q*x)/(k q)) ∧
        (∀ x∈Icc 0 d, 0<capValue H a q (k q) x) ∧
        capSlope H a q (k q) d + rootH vc q (k q)*capValue H a q (k q) d = 0 := by
  let b := π/a
  have hb : 0<b := div_pos pi_pos ha
  have hp := robin_positive H hd hU mass (b := b) vc
  have hpos : ∀ᶠ q in atTop, 0<leftL H d vc q b ∧ ∀ k∈Icc (b/2) b, 0<leftN H d vc q k := by
    filter_upwards [hp] with q hq
    have hleft := (hq b ⟨hb.le,le_rfl⟩).2 0 (left_mem_Icc.mpr hd.le)
    have hn : n H q b 0=1 := by simp [n,(neumann_initial H _ _).1]
    have hs : s H q b 0=0 := by simp [s,(dirichlet_initial H _ _).1]
    refine ⟨by simpa [capLeft,leftL,hn,hs] using hleft,fun k hk =>
      (hq k ⟨(half_pos hb).le.trans hk.1,hk.2⟩).1⟩
  obtain ⟨k,hk,hR⟩ := select_cap ha (Eventually.of_forall (fun q => (capWall_cont H a d vc q).continuousOn))
    hpos (fun k _ => robin_short H hd hU mass k vc)
  have htop := rootH_top vc hvc hk
  refine ⟨k,hk,htop,?_⟩
  filter_upwards [hR,hp,htop.eventually_gt_atTop 0] with q hq hbar hdec
  let p := k q
  have hp0 : 0<p := (half_pos hb).trans hq.1.1
  obtain ⟨hN,hB⟩ := hbar p ⟨hp0.le,hq.1.2.le⟩
  have hpa : p*a<π := (lt_div_iff₀ ha).mp hq.1.2
  have hlo : π/2<p*a := by linarith [(div_mul_cancel₀ π ha.ne'),mul_lt_mul_of_pos_right hq.1.1 ha]
  have hcos : Real.cos (p*a)<0 := Real.cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith [pi_pos])
  have hs : Real.sin (p*a)/p = (-Real.cos (p*a)/leftN H d vc q p)*leftL H d vc q p := by
    have hw := hq.2
    change leftN H d vc q p*Real.sin (p*a)+leftL H d vc q p*p*Real.cos (p*a)=0 at hw
    field_simp [hp0.ne',hN.ne']
    linear_combination hw
  have hshape (x : ℝ) : capValue H a q p x =
      (-Real.cos (p*a)/leftN H d vc q p) *
      capLeft (n H q p) (dn H q p) (s H q p) (ds H q p) d (rootH vc q p) x := by
    rw [capValue,hs,capLeft,← leftL,← leftN]
    field_simp [hN.ne']; ring
  have hder (x : ℝ) : capSlope H a q p x =
      (-Real.cos (p*a)/leftN H d vc q p) *
      capLeftSlope (n H q p) (dn H q p) (s H q p) (ds H q p) d (rootH vc q p) x := by
    rw [capSlope,hs,capLeftSlope,← leftL,← leftN]
    field_simp [hN.ne']; ring
  have he := cap_endpoint d (rootH vc q p) (real_det H q p hd.le)
  refine ⟨hq.1,hq.2,hdec,?_,?_,?_,?_⟩
  · have hh : 0<q^2*vc-p^2 := Real.sqrt_pos.mp hdec
    change (Real.sqrt (q^2*vc-p^2))^2+p^2=_
    rw [Real.sq_sqrt hh.le]; ring
  · intro x hx
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hp0 hx.1)
      ((mul_le_mul_of_nonneg_left hx.2 hp0.le).trans_lt hpa)) hp0
  · intro x hx
    exact hshape x ▸ mul_pos (div_pos (neg_pos.mpr hcos) hN) (hB x hx)
  · change capSlope H a q p d+_ * capValue H a q p d=0
    rw [hshape,hder,he.1,he.2]
    ring

end ABCFormal.ProfilePoleCap
