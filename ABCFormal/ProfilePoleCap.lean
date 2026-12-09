import ABCFormal.ProfilePole
import ABCFormal.ProfileTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Selection of the physical capped branch. A Robin mode is positive
through the barrier by an exact reduction-of-order identity. The largest
matching root below the first Dirichlet frequency converges to it. -/
noncomputable section
namespace ABCFormal.ProfilePoleCap
open Set Filter Real MeasureTheory Metric
open scoped Topology Interval

def capLeft (n dn s ds : ℝ → ℝ) (d h x : ℝ) :=
  (ds d+h*s d)*n x - (dn d+h*n d)*s x

def capLeftSlope (n dn s ds : ℝ → ℝ) (d h x : ℝ) :=
  (ds d+h*s d)*dn x - (dn d+h*n d)*ds x

theorem cap_endpoint {n dn s ds : ℝ → ℝ} (d h : ℝ)
    (hw : n d*ds d-s d*dn d=1) :
    capLeft n dn s ds d h d = 1 ∧ capLeftSlope n dn s ds d h d = -h := by
  constructor
  · unfold capLeft
    linear_combination hw
  · unfold capLeftSlope
    linear_combination -h*hw

/-- Positivity of the backwards Robin solution throughout the barrier. The
Neumann column can remain nonoscillatory even if the potential vanishes
on some subsets; the coefficient need not be positive pointwise. -/
theorem cap_barrier_positive {n dn s ds : ℝ → ℝ} {d h : ℝ}
    (hn : Continuous n) (hs : Continuous s)
    (hnd : ∀ x ∈ Ioo 0 d, HasDerivWithinAt n (dn x) (Ioi x) x)
    (hsd : ∀ x ∈ Ioo 0 d, HasDerivWithinAt s (ds x) (Ioi x) x)
    (hW : ∀ x∈Icc 0 d, n x*ds x-s x*dn x=1)
    (hpos : ∀ x∈Icc 0 d, 0<n x) (hN : 0≤dn d+h*n d)
    {x : ℝ} (hx : x∈Icc 0 d) : 0<capLeft n dn s ds d h x := by
  have hr : d∈Icc 0 d := ⟨hx.1.trans hx.2, le_rfl⟩
  have hsub : Icc x d ⊆ Icc 0 d := fun y hy => ⟨hx.1.trans hy.1,hy.2⟩
  have hloc {y : ℝ} (hy : y∈Ioo x d) : y∈Ioo 0 d := ⟨hx.1.trans_lt hy.1,hy.2⟩
  have hcont := (hs.continuousOn (s:=Icc x d)).div hn.continuousOn
    (fun y hy => (hpos y (hsub hy)).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f:=fun y => s y/n y) (f':=fun y => 1/(n y)^2) hx.2 hcont
    (fun y hy => ((hsd y (hloc hy)).div (hnd y (hloc hy)) (hpos y (hsub (Ioo_subset_Icc_self hy))).ne').congr_deriv
      (by rw [mul_comm (ds y),hW y (hsub (Ioo_subset_Icc_self hy))]))
    ((continuousOn_const.div (hn.pow 2).continuousOn fun y hy =>
      pow_ne_zero _ (hpos y (hsub hy)).ne').intervalIntegrable_of_Icc hx.2)
  have hposI := intervalIntegral.integral_nonneg (μ:=volume) hx.2 (f:=fun y => 1/(n y)^2)
    (fun y _ => by positivity)
  rw [hint] at hposI
  have hh : capLeft n dn s ds d h x =
      n x * (1/n d + (dn d+h*n d)*(s d/n d - s x/n x)) := by
    unfold capLeft
    field_simp [(hpos x hx).ne',(hpos d hr).ne']
    linear_combination n x * (hW d hr)
  rw [hh]
  exact mul_pos (hpos x hx) (add_pos_of_pos_of_nonneg (one_div_pos.mpr (hpos d hr))
    (mul_nonneg hN hposI))

def capWall (a : ℝ) (L N : ℝ → ℝ → ℝ) (q k : ℝ) : ℝ :=
  N q k*sin (k*a)+L q k*k*cos (k*a)

/-- Shooting with an energy-dependent Robin boundary condition. The sign
at the upper endpoint is retained exactly. At each strictly lower fixed
momentum only pointwise convergence of the effective Robin length is used. -/
theorem select_cap {a : ℝ} (ha : 0<a) {L N : ℝ → ℝ → ℝ}
    (hcont : ∀ᶠ q in atTop, ContinuousOn (capWall a L N q) (Icc ((π/a)/2) (π/a)))
    (hpos : ∀ᶠ q in atTop, 0<L q (π/a) ∧ ∀ k∈Icc ((π/a)/2) (π/a), 0<N q k)
    (hshort : ∀ k∈Ioo ((π/a)/2) (π/a), Tendsto (fun q => L q k/N q k) atTop (𝓝 0)) :
    ∃ k : ℝ → ℝ, Tendsto k atTop (𝓝 (π/a)) ∧ ∀ᶠ q in atTop,
      k q∈Ioo ((π/a)/2) (π/a) ∧ capWall a L N q (k q)=0 := by
  let b := π/a
  have hb : 0<b := div_pos pi_pos ha
  have hba : b*a=π := div_mul_cancel₀ π ha.ne'
  let good := fun q => {z∈Icc (b/2) b | capWall a L N q z=0}
  have hi : ∀ᶠ q in atTop, capWall a L N q b<0 := by
    filter_upwards [hpos] with q hh
    simp only [capWall,hba,sin_pi,cos_pi,mul_zero,zero_add,mul_neg_one]
    exact neg_neg_of_pos (mul_pos hh.1 hb)
  have hSign (k : ℝ) (hk : k∈Ioo (b/2) b) : ∀ᶠ q in atTop, 0<capWall a L N q k := by
    have h0 : 0<sin (k*a) := sin_pos_of_pos_of_lt_pi (mul_pos ((half_pos hb).trans hk.1) ha)
      (hba ▸ mul_lt_mul_of_pos_right hk.2 ha)
    have hlim := (hshort k hk).mul_const (k*cos (k*a))
    rw [zero_mul] at hlim
    have H := (hlim.const_add (sin (k*a)))
    rw [add_zero] at H
    filter_upwards [hpos,H.eventually (Ioi_mem_nhds h0)] with q hN hG
    have hn := hN.2 k (Ioo_subset_Icc_self hk)
    have hh : capWall a L N q k = N q k*(sin (k*a)+(L q k/N q k)*(k*cos (k*a))) := by
      unfold capWall
      field_simp [hn.ne']
    rw [hh]
    exact mul_pos hn hG
  have hAfter (k : ℝ) (hk : k∈Ioo (b/2) b) :
      ∀ᶠ q in atTop, ∃ v∈good q, k<v := by
    filter_upwards [hSign k hk,hi,hcont] with q h1 h2 h3
    have hsub : Icc k b ⊆ Icc (b/2) b := fun x hx => ⟨hk.1.le.trans hx.1,hx.2⟩
    obtain ⟨v,hv,hw⟩ := intermediate_value_Ioo' hk.2.le (h3.mono hsub)
      (show 0∈Ioo (capWall a L N q b) (capWall a L N q k) from ⟨h2,h1⟩)
    exact ⟨v,⟨⟨hk.1.le.trans hv.1.le,hv.2.le⟩,hw⟩,hv.1⟩
  obtain ⟨k₀,hk₀,hk₁⟩ := exists_between (half_lt_self hb)
  let k := fun q => sSup (good q)
  have hgood : ∀ᶠ q in atTop, k q∈good q ∧ b/2<k q ∧ k q<b := by
    filter_upwards [hAfter k₀ ⟨hk₀,hk₁⟩,hcont,hi] with q ⟨v,hv,hv'⟩ hc hb'
    have hclosed : IsClosed (good q) := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hcompact : IsCompact (good q) := isCompact_Icc.of_isClosed_subset hclosed (fun z hz => hz.1)
    have hmax := hcompact.sSup_mem (Set.nonempty_of_mem hv)
    have hle : v ≤ k q := le_csSup hcompact.bddAbove hv
    have hz : capWall a L N q (k q)=0 := hmax.2
    exact ⟨hmax,hk₀.trans_le (hv'.le.trans hle),lt_of_le_of_ne hmax.1.2 (by intro hx; rw [hx] at hz; exact hb'.ne hz)⟩
  refine ⟨k,tendsto_order.mpr ⟨?_,?_⟩,hgood.mono (fun q hq => ⟨⟨hq.2.1,hq.2.2⟩,hq.1.2⟩)⟩
  · intro x hx
    obtain ⟨m,hm,hm'⟩ := exists_between (max_lt (half_lt_self hb) hx)
    filter_upwards [hAfter m ⟨(le_max_left _ _).trans_lt hm,hm'⟩] with q ⟨v,hv,hv'⟩
    have hbdd : BddAbove (good q) := ⟨b,fun z hz => hz.1.2⟩
    exact ((le_max_right _ _).trans_lt hm).trans_le (hv'.le.trans (le_csSup hbdd hv))
  · intro x hx
    exact hgood.mono fun _ hh => hh.2.2.trans hx

end ABCFormal.ProfilePoleCap
