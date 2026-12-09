import Twilight.HalfLineCoercivity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth L² graph approximation for the free Dirichlet operator

Dilating a fixed smooth compact cutoff approximates every smooth Dirichlet
function whose first two derivatives belong to L². This is intended for the
explicit free negative-energy Green solution, not an assumed Sobolev domain.
-/

noncomputable section
open MeasureTheory Filter Function
open scoped Topology ContDiff
namespace Twilight

private theorem halfLine_norm_toLp_sq {f : ℝ → ℂ} (hf : MemLp f 2 halfLineMeasure) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂halfLineMeasure := by
  have hi : @inner ℂ HalfLineSpace _ (hf.toLp f) (hf.toLp f) =
      ((∫ x, ‖f x‖ ^ 2 ∂halfLineMeasure : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply']
    exact (Complex.normSq_eq_norm_sq (f x) ▸ Complex.normSq_eq_conj_mul_self).symm
  calc
    _ = Complex.re (@inner ℂ HalfLineSpace _ (hf.toLp f) (hf.toLp f)) :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = _ := by rw [hi, Complex.ofReal_re]

private theorem halfLine_tendsto_toLp_of_dominated
    {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {B : ℝ → ℝ}
    (hF : ∀ n, MemLp (F n) 2 halfLineMeasure) (hf : MemLp f 2 halfLineMeasure)
    (hB : MemLp B 2 halfLineMeasure)
    (hb : ∀ n x, ‖F n x - f x‖ ≤ B x)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => ‖F n x - f x‖ ^ 2) halfLineMeasure := by
    exact ((hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable).norm.pow 2
  have hint : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ^ 2 ∂halfLineMeasure) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun n x => ‖F n x - f x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun x => B x ^ 2)
      hm hB.integrable_sq
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hb n x, norm_nonneg (F n x - f x)])
      (Eventually.of_forall fun x => by
        simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          ((hlim x).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))).norm.pow 2)
    simpa only [integral_zero] using h
  have hn (n : ℕ) : ‖(hF n).toLp (F n) - hf.toLp f‖ ^ 2 =
      ∫ x, ‖F n x - f x‖ ^ 2 ∂halfLineMeasure :=
    halfLine_norm_toLp_sq ((hF n).sub hf)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hint
  simp only [Function.comp_def, ← hn, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hs
  simpa only [dist_eq_norm] using hs

private def graphCutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private def graphScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem graphScale_pos (n : ℕ) : 0 < graphScale n := by
  unfold graphScale
  positivity

private theorem graphScale_le_one (n : ℕ) : graphScale n ≤ 1 := by
  unfold graphScale
  exact inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

private theorem graphScale_tendsto : Tendsto graphScale atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
    tendsto_natCast_atTop_atTop

private def scaledGraphCutoff (n : ℕ) (x : ℝ) : ℝ := graphCutoff (graphScale n * x)
private def scaledGraphCutoffSlope (n : ℕ) (x : ℝ) : ℝ :=
  graphScale n * deriv graphCutoff (graphScale n * x)
private def scaledGraphCutoffSecond (n : ℕ) (x : ℝ) : ℝ :=
  (graphScale n) ^ 2 * deriv (deriv graphCutoff) (graphScale n * x)

private theorem scaledGraphCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (scaledGraphCutoff n) :=
  graphCutoff.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem scaledGraphCutoff_compact (n : ℕ) : HasCompactSupport (scaledGraphCutoff n) :=
  graphCutoff.hasCompactSupport.comp_homeomorph
    (Homeomorph.mulLeft₀ (graphScale n) (graphScale_pos n).ne')

private theorem scaledGraphCutoff_hasDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (scaledGraphCutoff n) (scaledGraphCutoffSlope n x) x := by
  have hc : ContDiff ℝ ∞ (graphCutoff : ℝ → ℝ) := graphCutoff.contDiff
  have hd := (hc.differentiable (by simp) (graphScale n * x)).hasDerivAt
  change HasDerivAt (fun y => graphCutoff (graphScale n * y))
    (graphScale n * deriv graphCutoff (graphScale n * x)) x
  simpa only [Function.comp_def, mul_one, one_mul, mul_comm] using
    hd.comp x ((hasDerivAt_id x).const_mul (graphScale n))

private theorem scaledGraphCutoffSlope_hasDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (scaledGraphCutoffSlope n) (scaledGraphCutoffSecond n x) x := by
  have hc : ContDiff ℝ ∞ (deriv graphCutoff) :=
    (contDiff_infty_iff_deriv.mp graphCutoff.contDiff).2
  have hd := ((hc.differentiable (by simp) (graphScale n * x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul (graphScale n))).const_mul (graphScale n)
  apply hd.congr_deriv
  simp only [scaledGraphCutoffSecond, mul_one]
  ring

private theorem scaledGraphCutoff_limits (x : ℝ) :
    Tendsto (fun n => scaledGraphCutoff n x) atTop (𝓝 1) ∧
    Tendsto (fun n => scaledGraphCutoffSlope n x) atTop (𝓝 0) ∧
    Tendsto (fun n => scaledGraphCutoffSecond n x) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => graphScale n * x) atTop (𝓝 0) := by
    simpa using graphScale_tendsto.mul_const x
  have hc : ContDiff ℝ ∞ (deriv graphCutoff) :=
    (contDiff_infty_iff_deriv.mp graphCutoff.contDiff).2
  have hc' : ContDiff ℝ ∞ (deriv (deriv graphCutoff)) :=
    (contDiff_infty_iff_deriv.mp hc).2
  have hzero : graphCutoff 0 = 1 := graphCutoff.one_of_mem_closedBall (by simp [graphCutoff])
  refine ⟨?_, ?_, ?_⟩
  · simpa only [scaledGraphCutoff, hzero, Function.comp_def] using (graphCutoff.contDiff : ContDiff ℝ ∞ (graphCutoff : ℝ → ℝ)).continuous.continuousAt.tendsto.comp ht
  · simpa only [scaledGraphCutoffSlope, zero_mul, Function.comp_def] using
      graphScale_tendsto.mul (hc.continuous.continuousAt.tendsto.comp ht)
  · simpa only [scaledGraphCutoffSecond, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, Function.comp_def] using
      (graphScale_tendsto.pow 2).mul (hc'.continuous.continuousAt.tendsto.comp ht)

private theorem scaledGraphCutoff_bounds : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ n x, ‖scaledGraphCutoff n x‖ ≤ 1 ∧
      ‖scaledGraphCutoffSlope n x‖ ≤ C₁ ∧ ‖scaledGraphCutoffSecond n x‖ ≤ C₂ := by
  have hc : ContDiff ℝ ∞ (deriv graphCutoff) :=
    (contDiff_infty_iff_deriv.mp graphCutoff.contDiff).2
  have hc' : ContDiff ℝ ∞ (deriv (deriv graphCutoff)) :=
    (contDiff_infty_iff_deriv.mp hc).2
  obtain ⟨C₁, hC₁⟩ := graphCutoff.hasCompactSupport.deriv.exists_bound_of_continuous hc.continuous
  obtain ⟨C₂, hC₂⟩ := graphCutoff.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hc'.continuous
  have h₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have h₂ : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  refine ⟨C₁, C₂, h₁, h₂, ?_⟩
  intro n x
  have hn := graphScale_pos n
  have hn1 := graphScale_le_one n
  refine ⟨?_, ?_, ?_⟩
  · rw [scaledGraphCutoff, Real.norm_eq_abs, abs_of_nonneg graphCutoff.nonneg]
    exact graphCutoff.le_one
  · rw [scaledGraphCutoffSlope, norm_mul, Real.norm_eq_abs, abs_of_pos hn]
    exact (mul_le_mul hn1 (hC₁ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul C₁)
  · rw [scaledGraphCutoffSecond, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul (show graphScale n ^ 2 ≤ 1 by nlinarith) (hC₂ _)
      (norm_nonneg _) (by norm_num)).trans_eq (one_mul C₂)

private def graphApprox (n : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ := scaledGraphCutoff n x • f x

private theorem graphApprox_smooth (n : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (graphApprox n f) := (scaledGraphCutoff_smooth n).smul hf

private theorem graphApprox_compact (n : ℕ) (f : ℝ → ℂ) : HasCompactSupport (graphApprox n f) :=
  (scaledGraphCutoff_compact n).smul_right

private theorem graphApprox_second (n : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    deriv (deriv (graphApprox n f)) x =
      (scaledGraphCutoffSecond n x • f x + scaledGraphCutoffSlope n x • deriv f x) +
      (scaledGraphCutoffSlope n x • deriv f x + scaledGraphCutoff n x • deriv (deriv f) x) := by
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hd (x : ℝ) := (hf.differentiable (by simp) x).hasDerivAt
  have hd' (x : ℝ) := (hf'.differentiable (by simp) x).hasDerivAt
  have hfirst : deriv (graphApprox n f) = fun x =>
      scaledGraphCutoffSlope n x • f x + scaledGraphCutoff n x • deriv f x := by
    funext x
    change deriv (scaledGraphCutoff n • f) x = _
    simpa only [add_comm] using! ((scaledGraphCutoff_hasDeriv n x).smul (hd x)).deriv
  rw [hfirst]
  convert (((scaledGraphCutoffSlope_hasDeriv n x).smul (hd x)).add
    ((scaledGraphCutoff_hasDeriv n x).smul (hd' x))).deriv using 1; abel

/-- Smooth Dirichlet functions with their first two derivatives in the actual
half-line L² space are graph limits of the concrete compact smooth core. -/
theorem smoothDirichlet_mem_closureGraph {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hL : MemLp f 2 halfLineMeasure) (hL' : MemLp (deriv f) 2 halfLineMeasure)
    (hL'' : MemLp (deriv (deriv f)) 2 halfLineMeasure) :
    (hL.toLp f, hL''.neg.toLp (-deriv (deriv f))) ∈
      dirichletCoreOperator.graph.topologicalClosure := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := scaledGraphCutoff_bounds
  have hmem (n : ℕ) : MemLp (graphApprox n f) 2 halfLineMeasure :=
    (graphApprox_smooth n hf).continuous.memLp_of_hasCompactSupport (graphApprox_compact n f)
  have hsmooth (n : ℕ) : ContDiff ℝ ∞ (deriv (deriv (graphApprox n f))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (graphApprox_smooth n hf)).2).2
  have hmem'' (n : ℕ) : MemLp (deriv (deriv (graphApprox n f))) 2 halfLineMeasure :=
    (hsmooth n).continuous.memLp_of_hasCompactSupport (graphApprox_compact n f).deriv.deriv
  have hconv : Tendsto (fun n => (hmem n).toLp (graphApprox n f)) atTop (𝓝 (hL.toLp f)) := by
    apply halfLine_tendsto_toLp_of_dominated hmem hL (hL.norm.const_mul 2)
    · intro n x
      have hm := mul_le_mul_of_nonneg_right (hb n x).1 (norm_nonneg (f x))
      have ht := norm_sub_le (graphApprox n f x) (f x)
      simp only [graphApprox, norm_smul, one_mul] at hm ht
      change ‖scaledGraphCutoff n x • f x - f x‖ ≤ 2 * ‖f x‖
      linarith
    · intro x
      simpa only [graphApprox, one_smul] using (scaledGraphCutoff_limits x).1.smul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))
  let B : ℝ → ℝ := fun x => C₂ * ‖f x‖ + (2 * C₁) * ‖deriv f x‖ + 2 * ‖deriv (deriv f) x‖
  have hB : MemLp B 2 halfLineMeasure :=
    ((hL.norm.const_mul C₂).add (hL'.norm.const_mul (2 * C₁))).add (hL''.norm.const_mul 2)
  have hconv'' : Tendsto (fun n => (hmem'' n).toLp (deriv (deriv (graphApprox n f))))
      atTop (𝓝 (hL''.toLp (deriv (deriv f)))) := by
    apply halfLine_tendsto_toLp_of_dominated hmem'' hL'' hB
    · intro n x
      rw [graphApprox_second n hf x]
      have h₁ := mul_le_mul_of_nonneg_right (hb n x).2.2 (norm_nonneg (f x))
      have h₂ := mul_le_mul_of_nonneg_right (hb n x).2.1 (norm_nonneg (deriv f x))
      have h₃ := mul_le_mul_of_nonneg_right (hb n x).1 (norm_nonneg (deriv (deriv f) x))
      have hsum := norm_add_le
        (scaledGraphCutoffSecond n x • f x + scaledGraphCutoffSlope n x • deriv f x)
        (scaledGraphCutoffSlope n x • deriv f x + scaledGraphCutoff n x • deriv (deriv f) x)
      have ha := norm_add_le (scaledGraphCutoffSecond n x • f x) (scaledGraphCutoffSlope n x • deriv f x)
      have hb' := norm_add_le (scaledGraphCutoffSlope n x • deriv f x)
        (scaledGraphCutoff n x • deriv (deriv f) x)
      have hd := norm_sub_le
        ((scaledGraphCutoffSecond n x • f x + scaledGraphCutoffSlope n x • deriv f x) +
        (scaledGraphCutoffSlope n x • deriv f x + scaledGraphCutoff n x • deriv (deriv f) x))
        (deriv (deriv f) x)
      simp only [norm_smul, one_mul] at h₁ h₂ h₃ ha hb'
      change _ ≤ C₂ * ‖f x‖ + (2 * C₁) * ‖deriv f x‖ + 2 * ‖deriv (deriv f) x‖
      linarith
    · intro x
      obtain ⟨h₀, h₁, h₂⟩ := scaledGraphCutoff_limits x
      have h : Tendsto (fun n =>
          (scaledGraphCutoffSecond n x • f x + scaledGraphCutoffSlope n x • deriv f x) +
          (scaledGraphCutoffSlope n x • deriv f x + scaledGraphCutoff n x • deriv (deriv f) x))
          atTop (𝓝 ((0 : ℝ) • f x + (0 : ℝ) • deriv f x +
            ((0 : ℝ) • deriv f x + (1 : ℝ) • deriv (deriv f) x))) :=
        ((h₂.smul tendsto_const_nhds).add (h₁.smul tendsto_const_nhds)).add
          ((h₁.smul tendsto_const_nhds).add (h₀.smul tendsto_const_nhds))
      simpa only [graphApprox_second _ hf, zero_smul, one_smul, zero_add] using h
  have hg (n : ℕ) : ((hmem n).toLp (graphApprox n f),
      (hmem'' n).neg.toLp (-deriv (deriv (graphApprox n f)))) ∈ dirichletCoreOperator.graph := by
    rw [dirichletCoreOperator_graph]
    refine ⟨graphApprox n f, graphApprox_smooth n hf, graphApprox_compact n f, ?_,
      (hmem n).coeFn_toLp, (hmem'' n).neg.coeFn_toLp⟩
    simp [graphApprox, hf0]
  have hneg : Tendsto (fun n => (hmem'' n).neg.toLp (-deriv (deriv (graphApprox n f))))
      atTop (𝓝 (hL''.neg.toLp (-deriv (deriv f)))) := hconv''.neg
  exact mem_closure_of_tendsto (hconv.prodMk_nhds hneg) (Eventually.of_forall hg)

end Twilight
