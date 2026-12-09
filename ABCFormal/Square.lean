import Twilight.EntireEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Matched threshold data for the rectangular barriers

The well is (0,1); w is energy measured from the exterior floor -s².
In B the physical barrier height q² satisfies β²=q²+s². A is s=0.
All transfer entries below are entire in w, including at the well floor.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ABCFormal.Square
open Twilight

/-- Regular threshold solution on the well with initial derivative one. -/
def h (s x : ℝ) : ℝ := if s = 0 then x else Real.sinh (s*x)/s

theorem h_pos {s x : ℝ} (hs : 0 ≤ s) (hx : 0 < x) : 0 < h s x := by
  by_cases hz : s = 0
  · simpa [h, hz] using hx
  · have hs' := lt_of_le_of_ne hs (Ne.symm hz)
    simpa only [h, ite_eq_right hz] using div_pos (Real.sinh_pos_iff.mpr (mul_pos hs' hx)) hs'

theorem h_continuous (s : ℝ) : Continuous (h s) := by
  change Continuous (fun x => h s x)
  by_cases hs : s = 0
  · subst s
    have he : h 0 = id := by funext x; simp [h]
    change Continuous (h 0)
    rw [he]
    exact continuous_id
  · simp only [h, ite_eq_right hs]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const s

/-- Positive overlap for the boxed ground mode (normalization omitted). -/
theorem ground_overlap_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < ∫ x in (0:ℝ)..1, h s x * Real.sin (Real.pi*x) := by
  apply intervalIntegral.integral_pos (by norm_num)
    (((h_continuous s).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn)
  · intro x hx
    apply mul_nonneg (h_pos hs hx.1).le
    apply Real.sin_nonneg_of_mem_Icc
    exact ⟨mul_nonneg Real.pi_pos.le hx.1.le, by
      simpa using (mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le)⟩
  · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, mul_pos (h_pos hs (by norm_num)) ?_⟩
    change 0 < Real.sin (Real.pi*(1/2:ℝ))
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]

/-- Exterior slope of the regular solution at zero exterior momentum. -/
def slope (s β L : ℝ) : ℝ :=
  β * Real.sinh (β*L) * h s 1 + Real.cosh (β*L) * Real.cosh s

theorem slope_pos {s β L : ℝ} (hs : 0 ≤ s) (hb : 0 < β) (hL : 0 < L) :
    0 < slope s β L := by
  exact add_pos (mul_pos (mul_pos hb (Real.sinh_pos_iff.mpr (mul_pos hb hL)))
        (h_pos hs (by norm_num))) (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))

/-- Regular solution and its derivative in the well at shifted energy w. -/
def well (s x : ℝ) (w : ℂ) : ℂ := energyBarrierSine x ((s:ℂ)^2-w)
def wellD (s x : ℝ) (w : ℂ) : ℂ := energyBarrierCosine x ((s:ℂ)^2-w)

/-- At the exit of the barrier the Cauchy data of the regular solution are (U,V). -/
def U (s β L : ℝ) (w : ℂ) : ℂ :=
  wellD β L w * well s 1 w + well β L w * wellD s 1 w
def V (s β L : ℝ) (w : ℂ) : ℂ :=
  ((β:ℂ)^2-w) * well β L w * well s 1 w + wellD β L w * wellD s 1 w

def delta (s β L : ℝ) (w : ℂ) : ℂ := V s β L w ^ 2 + w*U s β L w ^ 2

/-- Density after removing the exterior momentum sqrt(w). -/
def densityFactor (s β L x y : ℝ) (w : ℂ) : ℂ :=
  well s x w * well s y w / ((Real.pi:ℂ)*delta s β L w)

theorem well_analytic (s x : ℝ) (w : ℂ) : AnalyticAt ℂ (well s x) w :=
  (analyticAt_energyBarrierSine _ _).comp (analyticAt_const.sub analyticAt_id)

theorem wellD_analytic (s x : ℝ) (w : ℂ) : AnalyticAt ℂ (wellD s x) w :=
  (analyticAt_energyBarrierCosine _ _).comp (analyticAt_const.sub analyticAt_id)

theorem well_zero (s x : ℝ) : well s x 0 = (h s x : ℂ) := by
  unfold well
  rw [sub_zero, energyBarrierSine_eq _ (rfl : (s:ℂ)^2 = _)]
  by_cases hs : s = 0
  · simp [hs, h]
  · simp [h, sinhOverK, hs, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sinh]

theorem wellD_zero (s x : ℝ) : wellD s x 0 = (Real.cosh (s*x):ℂ) := by
  unfold wellD
  rw [sub_zero, energyBarrierCosine_eq _ (rfl : (s:ℂ)^2 = _)]
  simp

theorem V_zero {β : ℝ} (hb : β ≠ 0) (s L : ℝ) : V s β L 0 = (slope s β L : ℂ) := by
  unfold V slope
  rw [well_zero, well_zero, wellD_zero, wellD_zero]
  simp only [sub_zero, mul_one]
  have hr : β^2 * h β L = β * Real.sinh (β*L) := by
    rw [h, ite_eq_right hb]
    field_simp
  push_cast
  have hr' : (β:ℂ)^2*(h β L:ℂ) = (β:ℂ)*(Real.sinh (β*L):ℂ) := by exact_mod_cast hr
  rw [hr']
  push_cast
  rfl

theorem delta_zero {β : ℝ} (hb : β ≠ 0) (s L : ℝ) :
    delta s β L 0 = ((slope s β L:ℂ)^2) := by simp [delta, V_zero hb]

theorem densityFactor_zero {β : ℝ} (hb : β ≠ 0) (s L x y : ℝ) :
    densityFactor s β L x y 0 = (h s x * h s y / (Real.pi*(slope s β L)^2) : ℝ) := by
  simp [densityFactor, well_zero, delta_zero hb, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow]

theorem densityFactor_zero_ne {s β L x y : ℝ} (hs : 0 ≤ s) (hb : 0 < β) (hL : 0 < L)
    (hx : 0 < x) (hy : 0 < y) : densityFactor s β L x y 0 ≠ 0 := by
  rw [densityFactor_zero hb.ne']
  apply Complex.ofReal_ne_zero.mpr
  exact (div_pos (mul_pos (h_pos hs hx) (h_pos hs hy))
    (mul_pos Real.pi_pos (sq_pos_of_pos (slope_pos hs hb hL)))).ne'

theorem delta_analytic (s β L : ℝ) (w : ℂ) : AnalyticAt ℂ (delta s β L) w := by
  have hU : AnalyticAt ℂ (U s β L) w :=
    ((wellD_analytic ..).mul (well_analytic ..)).add ((well_analytic ..).mul (wellD_analytic ..))
  have hV : AnalyticAt ℂ (V s β L) w :=
    (((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)).mul (well_analytic ..)).add
      ((wellD_analytic ..).mul (wellD_analytic ..))
  exact (hV.pow 2).add (analyticAt_id.mul (hU.pow 2))

theorem slope_exp (s β L : ℝ) :
    2*slope s β L = (β*h s 1 + Real.cosh s)*Real.exp (β*L) +
      (Real.cosh s-β*h s 1)*Real.exp (-(β*L)) := by
  unfold slope
  rw [Real.cosh_eq (β*L), Real.sinh_eq]
  ring

theorem slope_normalized (s β L : ℝ) :
    2*slope s β L / Real.exp (β*L) =
      β*h s 1 + Real.cosh s + (Real.cosh s-β*h s 1)*Real.exp (-(2*(β*L))) := by
  rw [slope_exp, Real.exp_neg, Real.exp_neg,
    show Real.exp (2*(β*L)) = Real.exp (β*L)^2 from Real.exp_nat_mul _ 2]
  have he := (Real.exp_pos (β*L)).ne'
  field_simp [he]

/-- Fixed height and increasing width. -/
theorem wide_slope_limit {β : ℝ} (s : ℝ) (hb : 0 < β) :
    Tendsto (fun L : ℝ => 2*slope s β L / Real.exp (β*L)) atTop
      (𝓝 (β*h s 1 + Real.cosh s)) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2) (Tendsto.const_mul_atTop hb tendsto_id))
  have hc : Tendsto (fun _ : ℝ => β*h s 1 + Real.cosh s) atTop
    (𝓝 (β*h s 1 + Real.cosh s)) := tendsto_const_nhds
  simp_rw [slope_normalized]
  simpa only [Function.comp_apply, id_eq, mul_zero, add_zero] using
    hc.add (he.const_mul (Real.cosh s-β*h s 1))

/-- Fixed width and increasing height, parameterized by the barrier momentum β at threshold. -/
theorem high_slope_limit {L : ℝ} (s : ℝ) (hL : 0 < L) :
    Tendsto (fun β : ℝ => 2*slope s β L / (β*Real.exp (β*L))) atTop
      (𝓝 (h s 1)) := by
  have hi : Tendsto (fun β : ℝ => Real.cosh s / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2) (Tendsto.atTop_mul_const hL tendsto_id))
  have hc : Tendsto (fun _ : ℝ => h s 1) atTop (𝓝 (h s 1)) := tendsto_const_nhds
  have hr : Tendsto (fun β : ℝ => h s 1 + Real.cosh s / β +
      (Real.cosh s / β-h s 1)*Real.exp (-(2*(β*L)))) atTop (𝓝 (h s 1)) := by
    simpa only [Function.comp_apply, id_eq, add_zero, mul_zero] using (hc.add hi).add ((hi.sub hc).mul he)
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
  have he' := (Real.exp_pos (β*L)).ne'
  calc
    _ = (β*h s 1+Real.cosh s+(Real.cosh s-β*h s 1)*Real.exp (-(2*(β*L)))) / β := by
      field_simp [hb.ne']
    _ = _ := by
      rw [← slope_normalized, div_div]
      rw [mul_comm (Real.exp (β*L)) β]

/-- The real positive part of the threshold kernel up to the universal constant.
For fixed preparation/observation one may replace the numerator by its overlap. -/
def tail (s β L N : ℝ) : ℝ := N / (slope s β L)^2

theorem tail_rescale {s β L : ℝ} (hs : 0 ≤ s) (hb : 0 < β) (hL : 0 < L)
    (N T : ℝ) :
    tail s β L N * T^2 * Real.exp (2*(β*L)) =
      4*N/(2*slope s β L/(T*Real.exp (β*L)))^2 := by
  rw [show Real.exp (2*(β*L)) = Real.exp (β*L)^2 from Real.exp_nat_mul _ 2]
  unfold tail
  have hV := (slope_pos hs hb hL).ne'
  have hE := (Real.exp_pos (β*L)).ne'
  field_simp [hV, hE]; ring

theorem high_tail_limit {s L : ℝ} (hs : 0 ≤ s) (hL : 0 < L) (N : ℝ) :
    Tendsto (fun β : ℝ => tail s β L N * β^2 * Real.exp (2*(β*L))) atTop
      (𝓝 (4*N/(h s 1)^2)) := by
  have hn := high_slope_limit s hL
  have hh := (h_pos hs (by norm_num : (0:ℝ)<1)).ne'
  have hc : Tendsto (fun _ : ℝ => 4*N) atTop (𝓝 (4*N)) := tendsto_const_nhds
  apply (hc.div (hn.pow 2) (pow_ne_zero _ hh)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
  exact (tail_rescale hs hb hL N β).symm

theorem wide_tail_limit {s β : ℝ} (hs : 0 ≤ s) (hb : 0 < β) (N : ℝ) :
    Tendsto (fun L : ℝ => tail s β L N * Real.exp (2*(β*L))) atTop
      (𝓝 (4*N/(β*h s 1+Real.cosh s)^2)) := by
  have hDen := (add_pos (mul_pos hb (h_pos hs (by norm_num : (0:ℝ)<1))) (Real.cosh_pos s)).ne'
  have hc : Tendsto (fun _ : ℝ => 4*N) atTop (𝓝 (4*N)) := tendsto_const_nhds
  apply (hc.div ((wide_slope_limit s hb).pow 2) (pow_ne_zero _ hDen)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  simpa only [Pi.div_apply, one_pow, mul_one, one_mul] using (tail_rescale hs hb hL N 1).symm

/-- If the energy shift is o(q²), the threshold or resonant barrier momentum is asymptotic to q. -/
theorem high_momentum_ratio (shift : ℝ → ℝ)
    (hshift : Tendsto (fun q : ℝ => shift q / q^2) atTop (𝓝 0)) :
    Tendsto (fun q : ℝ => Real.sqrt (q^2 + shift q)/q) atTop (𝓝 1) := by
  have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp (hc.add hshift)
  simp only [add_zero, Real.sqrt_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  change Real.sqrt (1 + shift q / q^2) = _
  rw [show 1 + shift q / q^2 = (q^2+shift q)/q^2 by field_simp [hq.ne']]
  rw [Real.sqrt_div' _ (sq_nonneg q), Real.sqrt_sq hq.le]

theorem determinant_pair (s β L : ℝ) {w p : ℂ} (hp : p^2 = w) :
    (V s β L w - Complex.I*p*U s β L w) *
      (V s β L w + Complex.I*p*U s β L w) = delta s β L w := by
  calc
    _ = (V s β L w)^2 - (Complex.I*p*U s β L w)^2 := by ring
    _ = _ := by simp [delta, mul_pow, hp, Complex.I_sq]

end ABCFormal.Square
