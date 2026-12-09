import ABCFormal.Square
import ABCFormal.Threshold
import ABCFormal.Action

/-! The section of the downward cut adjoining the true exterior endpoint
has a nonzero normalized limit for the matched rectangular-barrier kernel.
Here its constant rotation and the exterior-threshold phase have been
factored out. This does not identify a full-line Fourier/Stone integral with
the local vertical segment. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ABCFormal.Square

def ray (v : ℝ) : ℂ := -(v:ℂ)*Complex.I

theorem ray_continuous : Continuous ray :=
  Complex.continuous_ofReal.neg.mul continuous_const

@[simp] theorem ray_zero : ray 0 = 0 := by simp [ray]

/-- There is a common downward-cut height for all observation and source
positions. The nonzero coefficient is the product of their two profiles. -/
theorem matched_local_cut_limit {s β L : ℝ} (hs : 0 ≤ s) (hb : 0 < β) (hL : 0 < L) :
    ∃ d : ℝ, 0 < d ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      let F := fun v : ℝ => densityFactor s β L x y (ray v)
      let c := (Real.sqrt Real.pi / 2) • F 0
      c ≠ 0 ∧ Tendsto (fun t : ℝ => (t^(3/2:ℝ)) • ABCFormal.finiteThreshold F d t)
        atTop (𝓝 c) := by
  have hD : Continuous (delta s β L) :=
    continuous_iff_continuousAt.mpr (fun w => (delta_analytic s β L w).continuousAt)
  have h0 : delta s β L (ray 0) ≠ 0 := by
    rw [ray_zero, delta_zero hb.ne']
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (slope_pos hs hb hL).ne')
  have hev : ∀ᶠ v : ℝ in 𝓝 0, delta s β L (ray v) ≠ 0 :=
    ((hD.comp ray_continuous).continuousAt (x := 0)).eventually_ne h0
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r/2, by positivity, ?_⟩
  intro x y hx hy
  let F := fun v : ℝ => densityFactor s β L x y (ray v)
  have hF : ContinuousOn F (Icc 0 (r/2)) := by
    intro v hv
    have hv' : v ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
      linarith [hv.2]
    have hne : delta s β L (ray v) ≠ 0 := hr' hv'
    have ha : AnalyticAt ℂ (densityFactor s β L x y) (ray v) :=
      ((well_analytic ..).mul (well_analytic ..)).div
        (analyticAt_const.mul (delta_analytic ..))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hne)
    exact (ha.continuousAt.comp ray_continuous.continuousAt).continuousWithinAt
  constructor
  · apply (smul_ne_zero (by positivity : (Real.sqrt Real.pi / 2) ≠ 0))
    simpa [F] using densityFactor_zero_ne hs hb hL hx hy
  · exact ABCFormal.finiteThreshold_limit (by positivity) hF

theorem log_tail_of_product {N : ℕ} {L c : ℝ} {v : ℝ → ℝ}
    (hc : 0 < c) (hop : ∀ᶠ t : ℝ in atTop, 0 < v t)
    (h : Tendsto (fun t : ℝ => v t * t^N * Real.exp (2*(L*t))) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => Real.log (1/v t)/t) atTop (𝓝 (2*L)) := by
  have hres := ABCFormal.Action.log_over_scale_of_pos_limit hc h tendsto_id
  have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hh := ((tendsto_const_nhds (x:=2*L)).add (hlog.const_mul (N:ℝ))).sub hres
  simp only [mul_zero, add_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards [hop, eventually_gt_atTop (0:ℝ)] with t hv ht
  dsimp
  rw [Real.log_mul (mul_pos hv (pow_pos ht N)).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_mul hv.ne' (pow_pos ht N).ne', Real.log_pow,
    Real.log_div one_ne_zero hv.ne', Real.log_one]
  field_simp [ht.ne']; ring

private theorem log_ratio_of_pole_limit {v a : ℝ → ℝ} {A r : ℝ} (hA : 0 < A)
    (ha : Tendsto a atTop (𝓝 A)) (hv : ∀ᶠ t in atTop, 0 < v t)
    (ht : Tendsto (fun t : ℝ => Real.log (1/v t)/t) atTop (𝓝 r)) :
    Tendsto (fun t : ℝ => Real.log (a t/v t)/t) atTop (𝓝 r) := by
  have hh := (ABCFormal.Action.log_over_scale_of_pos_limit hA ha tendsto_id).add ht
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [ha.eventually (Ioi_mem_nhds hA), hv] with t hat hvt
  dsimp
  rw [Real.log_div one_ne_zero hvt.ne', Real.log_one, Real.log_div (ne_of_gt hat) hvt.ne']
  ring

theorem high_log_tail {s L N : ℝ} (hs : 0 ≤ s) (hL : 0 < L) (hN : 0 < N) :
    Tendsto (fun β : ℝ => Real.log (1/tail s β L N)/β) atTop (𝓝 (2*L)) := by
  apply log_tail_of_product (N:=2)
    (div_pos (by positivity : 0 < 4*N) (sq_pos_of_pos (h_pos hs (by norm_num : (0:ℝ) < 1))))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
    exact div_pos hN (sq_pos_of_pos (slope_pos hs hb hL))
  · simpa only [mul_comm L] using high_tail_limit hs hL N

theorem wide_log_tail {s β N : ℝ} (hs : 0 ≤ s) (hb : 0 < β) (hN : 0 < N) :
    Tendsto (fun L : ℝ => Real.log (1/tail s β L N)/L) atTop (𝓝 (2*β)) := by
  apply log_tail_of_product (N:=0)
    (div_pos (by positivity : 0 < 4*N)
      (sq_pos_of_pos (add_pos (mul_pos hb (h_pos hs (by norm_num : (0:ℝ) < 1))) (Real.cosh_pos s))))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact div_pos hN (sq_pos_of_pos (slope_pos hs hb hL))
  · simpa only [pow_zero, mul_one] using wide_tail_limit hs hb N

/-- Increasing height, fixed exterior offset and geometric width.
Only hypotheses about the pole width and residue remain. The threshold input
of the envelope comparison has been derived from the exact matched slope. -/
theorem height_envelope_of_pole_data {s L N A : ℝ} {a γ : ℝ → ℝ}
    (hs : 0 ≤ s) (hL : 0 < L) (hN : 0 < N) (hA : 0 < A) (ha : Tendsto a atTop (𝓝 A))
    (hg : Tendsto (fun β : ℝ => Real.log (1/γ β)/β) atTop (𝓝 (2*L))) :
    Tendsto (fun β : ℝ => ABCFormal.Action.lateRoot
      (ABCFormal.Action.balanceData (a β) (tail s β L N) (γ β))/(β*L)) atTop (𝓝 10) := by
  have hv : ∀ᶠ β : ℝ in atTop, 0 < tail s β L N := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
    exact div_pos hN (sq_pos_of_pos (slope_pos hs hb hL))
  have H := ABCFormal.Action.coefficient_of_two_actions tendsto_id
    (by positivity : 0 < 2*(2*L)+3*(2*L))
    (log_ratio_of_pole_limit hA ha hv (high_log_tail hs hL hN)) hg
  have HH := H.div_const L
  convert HH using 1
  · funext β
    dsimp
    ring
  · congr 1
    field_simp [hL.ne']; ring

/-- Widening at fixed height: the two action momenta retain different values. -/
theorem width_envelope_of_pole_data {s β κ N A : ℝ} {a γ : ℝ → ℝ}
    (hs : 0 ≤ s) (hb : 0 < β) (hk : 0 < κ) (hN : 0 < N) (hA : 0 < A)
    (ha : Tendsto a atTop (𝓝 A))
    (hg : Tendsto (fun L : ℝ => Real.log (1/γ L)/L) atTop (𝓝 (2*κ))) :
    Tendsto (fun L : ℝ => ABCFormal.Action.lateRoot
      (ABCFormal.Action.balanceData (a L) (tail s β L N) (γ L))/(L*κ))
      atTop (𝓝 (6+4*β/κ)) := by
  have hv : ∀ᶠ L : ℝ in atTop, 0 < tail s β L N := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact div_pos hN (sq_pos_of_pos (slope_pos hs hb hL))
  have H := ABCFormal.Action.coefficient_of_two_actions tendsto_id
    (by positivity : 0 < 2*(2*β)+3*(2*κ))
    (log_ratio_of_pole_limit hA ha hv (wide_log_tail hs hb hN)) hg
  have HH := H.div_const κ
  convert HH using 1
  · funext L
    dsimp
    ring
  · congr 1
    field_simp [hk.ne']; ring

/-- The scalar survival amplitude for the unit vector √2 sin(πx) has two
ground-state overlaps. This numerator is independent of both barrier height and width. -/
def survivalNumerator (s : ℝ) : ℝ :=
  (Real.sqrt Real.pi/2) * 2 * (∫ x : ℝ in (0)..1, h s x * Real.sin (Real.pi*x))^2 / Real.pi

theorem survivalNumerator_pos {s : ℝ} (hs : 0 ≤ s) : 0 < survivalNumerator s :=
  div_pos (mul_pos (by positivity) (sq_pos_of_pos (ground_overlap_pos hs))) Real.pi_pos

end ABCFormal.Square
