import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The zero-energy action of a repulsive, fixed, piecewise continuous barrier.
A smooth positive majorant of the local momentum gives a two-sided logarithmic
estimate, also at turning points where the local momentum vanishes. -/
noncomputable section
namespace ABCFormal.ProfileAction
open Real Set Filter MeasureTheory
open scoped Interval Topology

/-- Changes of the positive momentum weight at cell endpoints have bounded cost. -/
private theorem endpoint {k y v : ℝ} (hk : 0 < k) (hy : 0 < y) (hv : 0 ≤ v) :
    |log (k*y+v) - log (y+v)| ≤ |log k| := by
  have hp : 0 < y+v := by positivity
  have hkp : 0 < k*y+v := by positivity
  have hmul : log (k*(y+v)) = log k+log (y+v) := log_mul hk.ne' hp.ne'
  rcases le_total k 1 with h|h
  · rw [abs_of_nonpos (log_nonpos hk.le h), abs_le]
    constructor
    · have hl := log_le_log (mul_pos hk hp) (show k*(y+v) ≤ k*y+v by
        nlinarith [mul_le_mul_of_nonneg_right h hv])
      linarith
    · have hl := log_le_log hkp (show k*y+v ≤ y+v by nlinarith [mul_le_mul_of_nonneg_right h hy.le])
      linarith [log_nonpos hk.le h]
  · rw [abs_of_nonneg (log_nonneg h), abs_le]
    constructor
    · have hl := log_le_log hp (show y+v ≤ k*y+v by nlinarith [mul_le_mul_of_nonneg_right h hy.le])
      linarith [log_nonneg h]
    · have hl := log_le_log hkp (show k*y+v ≤ k*(y+v) by nlinarith [mul_le_mul_of_nonneg_right h hv])
      linarith

/-- Differential estimate for the logarithm of the positive weighted state. -/
private theorem gauge_error {k dk y v q h e M : ℝ} (hq : 0<q) (he : 0<e)
    (hh : 0≤h) (hyk : 0<y) (hv : 0≤v) (hk : e≤k)
    (hd : |dk|≤M) (hl : h≤k) (hu : k-h≤3*e) :
    |(dk*y + k*v + q*h^2*y)/(k*y+v/q) - q*h| ≤ M/e+q*(3*e) := by
  let W := k*y+v/q
  have hW : 0<W := add_pos_of_pos_of_nonneg (mul_pos (he.trans_le hk) hyk) (div_nonneg hv hq.le)
  have hmy : e*y≤W := (mul_le_mul_of_nonneg_right hk hyk.le).trans
    (le_add_of_nonneg_right (div_nonneg hv hq.le))
  have hdiff : |v/q-h*y| ≤ W := by
    rw [abs_le]
    dsimp [W]
    constructor <;> nlinarith [div_nonneg hv hq.le, mul_le_mul_of_nonneg_right hl hyk.le,
      mul_nonneg hh hyk.le, mul_nonneg (he.trans_le hk).le hyk.le]
  have hdk : |dk*y|≤(M/e)*W := by
    rw [abs_mul,abs_of_pos hyk]
    apply (mul_le_mul_of_nonneg_right hd hyk.le).trans
    calc
      M*y = (M/e)*(e*y) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmy (div_nonneg ((abs_nonneg dk).trans hd) he.le)
  have hnon : 0≤q*(k-h) := mul_nonneg hq.le (sub_nonneg.mpr hl)
  have hcomp : |q*(k-h)*(v/q-h*y)| ≤ (q*(3*e))*W := by
    rw [abs_mul,abs_of_nonneg hnon]
    exact (mul_le_mul_of_nonneg_left hdiff hnon).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hq.le) hW.le)
  have hid : (dk*y+k*v+q*h^2*y)/(k*y+v/q)-q*h =
      (dk*y+q*(k-h)*(v/q-h*y))/W := by
    rw [div_sub' (show k*y+v/q ≠ 0 from hW.ne')]
    apply congrArg (fun u => u/W)
    field_simp [hq.ne']; ring
  rw [hid,abs_div,abs_of_pos hW,div_le_iff₀ hW]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (M/e)*W + (q*(3*e))*W := add_le_add hdk hcomp
    _ = _ := by ring

/-- The projective energy norm used to telescope adjacent continuous cells. -/
def logState (y v : ℝ → ℝ → ℝ) (q x : ℝ) := log (y q x+v q x/q)

/-- Arbitrary positive input data are allowed, including height-dependent ones.
Only the ODE in the open cell is used, so adjacent cells may have jumps in U. -/
theorem cell_estimate {a b : ℝ} (hab : a≤b) {h : ℝ→ℝ}
    (hh : ContinuousOn h (Icc a b)) (hpos : ∀ x∈Icc a b, 0≤h x)
    {y v : ℝ → ℝ → ℝ}
    (hcont : ∀ q>0, ContinuousOn (y q) (Icc a b) ∧ ContinuousOn (v q) (Icc a b))
    (hcone : ∀ q>0, ∀ x∈Icc a b, 0<y q x ∧ 0≤v q x)
    (hode : ∀ q>0, ∀ x∈Ioo a b, HasDerivWithinAt (y q) (v q x) (Ici x) x ∧
      HasDerivWithinAt (v q) (q^2*(h x)^2*y q x) (Ici x) x)
    {e : ℝ} (he : 0<e) :
    ∃ C : ℝ, ∀ q>0,
      |logState y v q b - logState y v q a - q * ∫ x in a..b, h x| ≤
        C + q*(3*e)*(b-a) := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn a b h hh e he
  let k := fun x : ℝ => p.eval x + 2*e
  let dk := fun x : ℝ => p.derivative.eval x
  have kcont : Continuous k := p.continuous.add continuous_const
  have dkcont : Continuous dk := p.derivative.continuous
  have kd (x : ℝ) : HasDerivAt k (dk x) x := (p.hasDerivAt x).add_const _
  have kbound (x : ℝ) (hx : x∈Icc a b) : e≤k x ∧ h x≤k x ∧ k x-h x≤3*e := by
    have H := abs_lt.mp (hp x hx)
    dsimp [k]
    constructor
    · linarith [hpos x hx]
    · constructor <;> linarith
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (continuous_abs.comp dkcont).continuousOn
  have hdb (x : ℝ) (hx : x∈Icc a b) : |dk x|≤M := hM (mem_image_of_mem _ hx)
  refine ⟨|log (k b)|+|log (k a)|+(M/e)*(b-a),?_⟩
  intro q hq
  let W := fun x : ℝ => k x*y q x+v q x/q
  let D := fun x : ℝ => (dk x*y q x+k x*v q x+q*(h x)^2*y q x)/W x
  have wpos (x : ℝ) (hx : x∈Icc a b) : 0<W x :=
    add_pos_of_pos_of_nonneg (mul_pos (he.trans_le (kbound x hx).1) (hcone q hq x hx).1)
      (div_nonneg (hcone q hq x hx).2 hq.le)
  have wc : ContinuousOn W (Icc a b) := (kcont.continuousOn.mul (hcont q hq).1).add
    ((hcont q hq).2.div_const q)
  have dc : ContinuousOn D (Icc a b) := (((dkcont.continuousOn.mul (hcont q hq).1).add
    (kcont.continuousOn.mul (hcont q hq).2)).add ((continuousOn_const.mul (hh.pow 2)).mul
    (hcont q hq).1)).div wc (fun x hx => (wpos x hx).ne')
  have dlog (x : ℝ) (hx : x∈Ioo a b) : HasDerivWithinAt (fun t => log (W t)) (D x) (Ici x) x := by
    obtain ⟨h1,h2⟩ := hode q hq x hx
    apply ((((kd x).hasDerivWithinAt.mul h1).add (h2.div_const q)).log (wpos x (Ioo_subset_Icc_self hx)).ne').congr_deriv
    dsimp [D,W]
    field_simp [hq.ne']
  have du : IntervalIntegrable D volume a b := dc.intervalIntegrable_of_Icc hab
  have hqu : IntervalIntegrable (fun x => q*h x) volume a b :=
    (continuousOn_const.mul hh).intervalIntegrable_of_Icc hab
  have hlog := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (wc.log (fun x hx => (wpos x hx).ne')) (fun x hx => (dlog x hx).mono Ioi_subset_Ici_self) du
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (f:=fun x => D x-q*h x) (C:=M/e+q*(3*e)) (by
      intro x hx
      have ht : x∈Icc a b := by rw [uIoc_of_le hab] at hx; exact ⟨hx.1.le,hx.2⟩
      exact gauge_error hq he (hpos x ht) (hcone q hq x ht).1 (hcone q hq x ht).2
        (kbound x ht).1 (hdb x ht) (kbound x ht).2.1 (kbound x ht).2.2)
  rw [intervalIntegral.integral_sub du hqu,hlog,intervalIntegral.integral_const_mul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at hint
  have bound (x : ℝ) (hx : x∈Icc a b) : |log (W x)-logState y v q x|≤|log (k x)| :=
    endpoint (he.trans_le (kbound x hx).1) (hcone q hq x hx).1 (div_nonneg (hcone q hq x hx).2 hq.le)
  have ha := abs_le.mp (bound a (left_mem_Icc.mpr hab))
  have hb := abs_le.mp (bound b (right_mem_Icc.mpr hab))
  rw [abs_le] at hint ⊢
  constructor <;> linarith

/-- Passing from the quantitative cell error to its sharp logarithmic slope. -/
theorem cell_limit {a b : ℝ} (hab : a≤b) {h : ℝ→ℝ}
    (hh : ContinuousOn h (Icc a b)) (hpos : ∀ x∈Icc a b, 0≤h x)
    {y v : ℝ → ℝ → ℝ}
    (hcont : ∀ q>0, ContinuousOn (y q) (Icc a b) ∧ ContinuousOn (v q) (Icc a b))
    (hcone : ∀ q>0, ∀ x∈Icc a b, 0<y q x ∧ 0≤v q x)
    (hode : ∀ q>0, ∀ x∈Ioo a b, HasDerivWithinAt (y q) (v q x) (Ici x) x ∧
      HasDerivWithinAt (v q) (q^2*(h x)^2*y q x) (Ici x) x) :
    Tendsto (fun q => (logState y v q b-logState y v q a)/q)
      atTop (𝓝 (∫ x in a..b, h x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := (ε/2)/(3*(b-a+1))
  have ha : 0 < b-a+1 := by linarith
  have he : 0 < e := div_pos (half_pos hε) (mul_pos (by norm_num) ha)
  obtain ⟨C,hC⟩ := cell_estimate hab hh hpos hcont hcone hode he
  have hsm : 3*e*(b-a) < ε/2 := by
    have hid : 3*e*(b-a+1)=ε/2 := by dsimp [e]; field_simp
    nlinarith
  have hsmall : Tendsto (fun q : ℝ => C/q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ), hsmall.eventually_lt_const (half_pos hε)]
    with q hq hδ
  rw [Real.dist_eq, div_sub' hq.ne', abs_div, abs_of_pos hq, div_lt_iff₀ hq]
  have hch := hC q hq
  have hhq := (div_lt_iff₀ hq).mp hδ
  nlinarith [mul_lt_mul_of_pos_right hsm hq]

end ABCFormal.ProfileAction
