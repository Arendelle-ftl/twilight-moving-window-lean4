import ABCFormal.ProfilePoleCap
import ABCFormal.ProfilePropagation

/-! Instantiation of real Robin shooting for the actual finite-jump profile. -/
noncomputable section
namespace ABCFormal.ProfilePoleCap
open Set Filter Real MeasureTheory Metric Complex ABCFormal.ProfileTransfer ABCFormal.ProfileBasis
open scoped Topology Interval ComplexConjugate
variable {U : ℝ → ℝ} (H : FiniteProfile U)

def n (q k x : ℝ) := ((neumann H q).y ((k:ℂ)^2) x).re
def dn (q k x : ℝ) := ((neumann H q).v ((k:ℂ)^2) x).re
def s (q k x : ℝ) := ((dirichlet H q).y ((k:ℂ)^2) x).re
def ds (q k x : ℝ) := ((dirichlet H q).v ((k:ℂ)^2) x).re
def rootH (vc q k : ℝ) := Real.sqrt (q^2*vc-k^2)
def leftN (d vc q k : ℝ) := dn H q k d + rootH vc q k*n H q k d
def leftL (d vc q k : ℝ) := ds H q k d + rootH vc q k*s H q k d

theorem real_columns (q k : ℝ) {x : ℝ} (hx : 0≤x) :
    (n H q k x : ℂ)=(neumann H q).y ((k:ℂ)^2) x ∧
    (dn H q k x : ℂ)=(neumann H q).v ((k:ℂ)^2) x ∧
    (s H q k x : ℂ)=(dirichlet H q).y ((k:ℂ)^2) x ∧
    (ds H q k x : ℂ)=(dirichlet H q).v ((k:ℂ)^2) x := by
  let h := realTransfer (neumann H) (dirichlet H) (neumann_initial H) (dirichlet_initial H) hx
  have get {z : ℂ} (hh : z=conj z) : (z.re:ℂ)=z := conj_eq_iff_re.mp hh.symm
  exact ⟨get (by simpa [entries] using h.realA q (k:ℂ)),get (by simpa [entries] using h.realC q (k:ℂ)),
    get (by simpa [entries] using h.realB q (k:ℂ)),get (by simpa [entries] using h.realD q (k:ℂ))⟩

theorem real_det (q k : ℝ) {x : ℝ} (hx : 0≤x) :
    n H q k x*ds H q k x - s H q k x*dn H q k x = 1 := by
  obtain ⟨hn,hv,hs,hj⟩ := real_columns H q k hx
  apply Complex.ofReal_injective
  push_cast
  rw [hn,hv,hs,hj]
  exact (realTransfer (neumann H) (dirichlet H) (neumann_initial H) (dirichlet_initial H) hx).det q (k:ℂ)

theorem capWall_cont (a d vc q : ℝ) : Continuous (capWall a (leftL H d vc) (leftN H d vc) q) := by
  let W := fun k : ℝ => (k:ℂ)^2
  have hW : Continuous W := continuous_ofReal.pow _
  have contY (u : Column (fun x => q^2*U x)) : Continuous (fun k : ℝ => (u.y (W k) d).re) :=
    continuous_re.comp ((continuous_iff_continuousAt.mpr (fun z => (u.ay d z).continuousAt)).comp hW)
  have contV (u : Column (fun x => q^2*U x)) : Continuous (fun k : ℝ => (u.v (W k) d).re) :=
    continuous_re.comp ((continuous_iff_continuousAt.mpr (fun z => (u.av d z).continuousAt)).comp hW)
  have hcap : Continuous (rootH vc q) := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  exact (((contV _).add (hcap.mul (contY _))).mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))).add
    ((((contV _).add (hcap.mul (contY _))).mul continuous_id).mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))

variable {d : ℝ} (hd : 0<d) (hU : ∀ x ∈ Icc 0 d, 0≤U x)
variable (mass : ∀ u v : ℝ, 0≤u → u<v → v≤d → 0<∫ x in u..v, U x)
include hd hU mass

theorem uniform_neumann_positive {b : ℝ} :
    ∀ᶠ q in atTop, ∀ k∈Icc 0 b,
      (∀ x∈Icc 0 d, 1/2 < n H q k x) ∧ v H q d/2<dn H q k d := by
  have hpos q x (hx : x∈Icc 0 d) := (positive_monotone H hU q).1 x hx
  have hi := ProfileEnergy.uniform_energy hd.le (ProfilePropagation.neumann_pair (D:=d) H)
    (fun q x hx => zero_lt_one.trans_le (hpos q x hx))
    (fun q => (positive_monotone H hU q).2.2.1)
    (fun _ hu _ ht hut => ratio_tendsto H hU mass hu.1 hut ht.2) (b^2) (1/2) (by norm_num)
  let T := entries (neumann H) (dirichlet H) d
  let K := fun q => v H q d
  have hT := ProfilePropagation.actual_asymptotic H hd hU mass (univ : Set ℂ)
  have hc : TendstoLocallyUniformlyOn (fun q p => T.C q p/(K q:ℂ)) (fun _ => (1:ℂ)) atTop univ :=
    ABCFormal.pathwise_locallyUniform' isOpen_univ hT.largeC
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hc (closedBall 0 b)
    (subset_univ _) (isCompact_closedBall ..)
  have hK := (ProfilePropagation.slope_atTop H hd hU mass).eventually_gt_atTop 0
  filter_upwards [hi,Metric.tendstoUniformlyOn_iff.mp hu (1/2) (by norm_num),hK] with q hi hu hK
  intro k hk
  have hkb : ‖(k:ℂ)‖≤b := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk.1] using hk.2
  have hk' : (k:ℂ)∈closedBall (0:ℂ) b := by simpa [mem_closedBall] using hkb
  have get {w : ℂ} (hw : ‖w-1‖<1/2) : 1/2<w.re := by
    have h1 := (abs_le.mp ((w-1).abs_re_le_norm.trans hw.le)).1
    have h2 := (neg_lt.mp <| (abs_lt.mp ((w-1).abs_re_le_norm.trans_lt hw)).1)
    simp only [Complex.sub_re,Complex.one_re] at h1 h2
    linarith
  constructor
  · intro x hx
    have hz : ‖(k:ℂ)^2‖≤b^2 := by rw [norm_pow]; gcongr
    have hh := get (hi _ hz _ hx).1
    change 1/2 < ((neumann H q).y ((k:ℂ)^2) x/(c H q x:ℂ)).re at hh
    rw [← (real_columns H q k hx.1).1,← Complex.ofReal_div,Complex.ofReal_re] at hh
    have hcx := hpos q x hx
    have hr := (lt_div_iff₀ (zero_lt_one.trans_le hcx)).mp hh
    linarith
  · have hn := hu (k:ℂ) hk'
    change dist (1:ℂ) _ < _ at hn
    rw [dist_comm,dist_eq_norm] at hn
    have hh := get hn
    change 1/2<((neumann H q).v ((k:ℂ)^2) d/(v H q d:ℂ)).re at hh
    rw [← (real_columns H q k hd.le).2.1,← Complex.ofReal_div, Complex.ofReal_re] at hh
    linarith [(lt_div_iff₀ hK).mp hh]

theorem robin_positive {b : ℝ} (vc : ℝ) :
    ∀ᶠ q in atTop, ∀ k∈Icc 0 b,
      0<leftN H d vc q k ∧ ∀ x∈Icc 0 d,
        0<capLeft (n H q k) (dn H q k) (s H q k) (ds H q k) d (rootH vc q k) x := by
  filter_upwards [uniform_neumann_positive H hd hU mass,
    (ProfilePropagation.slope_atTop H hd hU mass).eventually_gt_atTop 0] with q hh hk
  intro k hkb
  obtain ⟨hp,hd'⟩ := hh k hkb
  have hn := (show (0:ℝ)<1/2 by norm_num).trans (hp d (right_mem_Icc.mpr hd.le))
  have hN : 0<leftN H d vc q k := add_pos_of_pos_of_nonneg ((half_pos hk).trans hd')
    (mul_nonneg (Real.sqrt_nonneg _) hn.le)
  refine ⟨hN,?_⟩
  intro x hx
  apply cap_barrier_positive (Complex.continuous_re.comp ((neumann H q).cy _))
    (Complex.continuous_re.comp ((dirichlet H q).cy _)) _ _
    (fun x hx => real_det H q k hx.1)
    (fun x hx => (show (0:ℝ)<1/2 by norm_num).trans (hp x hx)) hN.le hx
  · intro x _
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x
      (((neumann H q).dy _ x).mono Ioi_subset_Ici_self)
  · intro x _
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x
      (((dirichlet H q).dy _ x).mono Ioi_subset_Ici_self)

end ABCFormal.ProfilePoleCap
