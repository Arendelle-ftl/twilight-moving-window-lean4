import ABCFormal.PaperMeasurableTransfer
import Mathlib.Analysis.Meromorphic.Basic

/-! Analytic dependence on energy after passing to the continuous
quasiderivative system of a measurable potential. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Set Complex Filter MeasureTheory
open scoped Topology Interval

private abbrev term (Q : ℝ → ℝ) (u : ℂ × ℂ) (n : ℕ) (z : ℂ) (x : ℝ) :=
  picardTerm (system Q z) u n x

private theorem action_joint {Q : ℝ → ℝ} (hQ : Continuous Q)
    {f : ℂ × ℝ → ℂ × ℂ} (hf : Continuous f) :
    Continuous (fun t : ℂ × ℝ => system Q t.1 t.2 (f t)) := by
  let c := (Complex.continuous_ofReal.comp hQ).comp (continuous_snd (X:=ℂ))
  exact ((c.mul hf.fst).add hf.snd).prodMk
    ((((c.pow 2).add continuous_fst).neg.mul hf.fst).sub (c.mul hf.snd))

private theorem term_joint {Q : ℝ → ℝ} (hQ : Continuous Q) (u : ℂ × ℂ) (n : ℕ) :
    Continuous (fun t : ℂ × ℝ => term Q u n t.1 t.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    let f := fun (k : ℂ) (x : ℝ) => system Q k x (term Q u n k x)
    have hc : Continuous f.uncurry := action_joint hQ ih
    exact intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0) hc

private theorem holomorphic_integral {f : ℂ → ℝ → ℂ} (hc : Continuous f.uncurry)
    (ha : ∀ t z, AnalyticAt ℂ (fun k => f k t) z) (z : ℂ) (x : ℝ) :
    AnalyticAt ℂ (fun k => ∫ t : ℝ in (0:ℝ)..x, f k t) z := by
  rcases le_total 0 x with hx|hx
  · exact analytic_integral_positive hc ha z hx
  have hc' := hc.comp (continuous_fst.prodMk continuous_snd.neg)
  have h := analytic_integral_positive (f:=fun k t => f k (-t)) hc' (fun t k => ha (-t) k) z (neg_nonneg.mpr hx)
  apply h.neg.congr
  filter_upwards with k
  change -(∫ t : ℝ in (0:ℝ)..(-x), f k (-t)) = _
  rw [intervalIntegral.integral_comp_neg,neg_neg,neg_zero,intervalIntegral.integral_symm]
  simp

set_option maxHeartbeats 1000000 in
private theorem term_analytic {Q : ℝ → ℝ} (hQ : Continuous Q) (u : ℂ × ℂ) (n : ℕ) (x : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun k => term Q u n k x) z := by
  induction n generalizing x z with
  | zero => exact analyticAt_const
  | succ n ih =>
    let f := fun k t => system Q k t (term Q u n k t)
    have hc : Continuous f.uncurry := action_joint hQ (term_joint hQ u n)
    have h1 (t k) : AnalyticAt ℂ (fun l => (term Q u n l t).1) k :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (ih t k)
    have h2 (t k) : AnalyticAt ℂ (fun l => (term Q u n l t).2) k :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (ih t k)
    have hL (t k) : AnalyticAt ℂ (fun l => (f l t).1) k :=
      (analyticAt_const.mul (h1 t k)).add (h2 t k)
    have hR (t k) : AnalyticAt ℂ (fun l => (f l t).2) k :=
      (((analyticAt_const.add analyticAt_id).neg.mul (h1 t k)).sub (analyticAt_const.mul (h2 t k)))
    have ht := (holomorphic_integral (f:=fun k t => (f k t).1) hc.fst hL z x).prod
      (holomorphic_integral (f:=fun k t => (f k t).2) hc.snd hR z x)
    apply ht.congr
    filter_upwards with k
    have hint : IntervalIntegrable (f k) volume 0 x :=
      (hc.comp (continuous_const (y:=k) |>.prodMk continuous_id)).intervalIntegrable (μ:=volume) 0 x
    exact Prod.ext ((ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hint)
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hint)

/-- Joint continuity in energy and position through merely measurable
potentials follows from local uniform convergence of the gauged Picard series. -/
theorem gauge_transfer_continuous {Q : ℝ → ℝ} (hQ : Continuous Q) (u : ℂ × ℂ) :
    Continuous (fun t : ℂ × ℝ => transfer Q t.1 u t.2) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let R := |t.2|+1
  let B := ‖t.1‖+1
  obtain ⟨K,hK,hbound⟩ := system_bound hQ R B
  let g := fun n : ℕ => ‖u‖*((K*R)^n/(n.factorial:ℝ))
  have hg : Summable g := (Real.summable_pow_div_factorial _).mul_left _
  let S := {w : ℂ × ℝ | ‖w.1‖ ≤ B ∧ |w.2| ≤ R}
  have near : S ∈ 𝓝 t :=
    ((continuous_fst.norm.continuousAt (x:=t)).eventually_le_const (by dsimp [B]; linarith)).and
    (((_root_.continuous_abs.comp continuous_snd).continuousAt (x:=t)).eventually_le_const
      (by dsimp [R]; linarith))
  apply ContinuousOn.continuousAt (s:=S) _ near
  apply continuousOn_tsum (fun n => (term_joint hQ u n).continuousOn) hg
  intro n w hw
  have bounds (L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |x| ≤ L → ∀ e, ‖system Q w.1 x e‖ ≤ C*‖e‖ := by
    obtain ⟨C,hC,h⟩ := system_bound hQ L ‖w.1‖
    exact ⟨C,hC,h w.1 le_rfl⟩
  have h := (picard_evolution_local _ u (system_cont hQ w.1) bounds).2 hK (hbound w.1 hw.1) n w.2 hw.2
  apply h.trans
  dsimp only [g]
  rw [mul_pow,mul_div_assoc',← mul_assoc]
  gcongr
  exact hw.2

theorem gauge_transfer_entire {Q : ℝ → ℝ} (hQ : Continuous Q) (u : ℂ × ℂ) (z : ℂ) (x : ℝ) :
    AnalyticAt ℂ (fun k => transfer Q k u x) z := by
  let R := |x|
  let B := ‖z‖+1
  obtain ⟨K,hK,hBound⟩ := system_bound hQ R B
  let b := fun n : ℕ => ‖u‖*((K*R)^n/(n.factorial:ℝ))
  have hb : Summable b := (Real.summable_pow_div_factorial _).mul_left _
  have H : DifferentiableOn ℂ (fun k => transfer Q k u x) (Metric.ball z 1) := by
    apply Complex.differentiableOn_tsum_of_summable_norm hb
      (fun n k _ => (term_analytic hQ u n x k).differentiableAt.differentiableWithinAt) Metric.isOpen_ball
    intro n k hk
    have hk' := Metric.mem_ball.mp hk
    have hn : ‖k‖ ≤ B := by dsimp [B]; linarith [norm_sub_norm_le k z,dist_eq_norm k z]
    have hlocal (L : ℝ) := system_bound hQ L ‖k‖
    have bounds (L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |x| ≤ L → ∀ a, ‖system Q k x a‖ ≤ C*‖a‖ := by
      obtain ⟨C,hC,h⟩ := hlocal L
      exact ⟨C,hC,h k le_rfl⟩
    have h := (picard_evolution_local _ u (system_cont hQ k) bounds).2 hK (hBound k hn) n x le_rfl
    simpa only [term,b,R,mul_pow,mul_div_assoc',mul_assoc] using h
  exact H.analyticAt (Metric.ball_mem_nhds _ (by norm_num))

/-- The entire ordinary Cauchy data comprise the wave and its physical slope.
The potential enters through its primitive. -/
theorem column_entire {Q : ℝ → ℝ} (hQ : Continuous Q) (u : ℂ × ℂ) (z : ℂ) (x : ℝ) :
    AnalyticAt ℂ (fun k => (column hQ k u).y x) z ∧
    AnalyticAt ℂ (fun k => (column hQ k u).slope x) z := by
  have hy := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (gauge_transfer_entire hQ u z x)
  have hr := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (gauge_transfer_entire hQ u z x)
  exact ⟨hy, (analyticAt_const.mul hy).add hr⟩

/-- In momentum the kernel is meromorphic at every point, including zeros
that become removable at a particular observation point. -/
theorem ordered_kernel_meromorphic {Q : ℝ → ℝ} (hQ : Continuous Q) (b x y : ℝ) (k : ℂ) :
    MeromorphicAt (fun l : ℂ =>
      let n := column hQ (l^2) (1,0)
      let s := column hQ (l^2) (0,1)
      PaperGreenAlgebra.ordered n.y s.y (n.slope b) (s.slope b) b l x y) k := by
  have ak : AnalyticAt ℂ (fun l : ℂ => l^2) k := analyticAt_id.pow 2
  have Y (u : ℂ × ℂ) (a : ℝ) := ((column_entire hQ u (k^2) a).1.comp (f := fun l : ℂ => l^2) ak)
  have D (u : ℂ × ℂ) (a : ℝ) := ((column_entire hQ u (k^2) a).2.comp (f := fun l : ℂ => l^2) ak)
  have aip : AnalyticAt ℂ (fun l : ℂ => I*l) k := analyticAt_const.mul analyticAt_id
  have F := (D (0,1) b).sub (aip.mul (Y (0,1) b))
  have H := ((aip.mul (Y (1,0) b)).sub (D (1,0) b))
  exact ((Y (0,1) (min x y)).mul ((F.mul (Y (1,0) (max x y))).add
    (H.mul (Y (0,1) (max x y))))).meromorphicAt.div F.meromorphicAt

end ABCFormal.PaperMeasurableTransfer
