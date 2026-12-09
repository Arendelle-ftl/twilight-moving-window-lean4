import Twilight.LaplaceBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc

/-!
# A regular square-root endpoint on a downward energy contour

The Bochner integral below is the local part after contour deformation, with
the Jacobian and the fixed square-root phase included in its coefficient.
No contour deformation is postulated here. Its identification with the real
spectral integral is a separate operator-specific statement.

A right-continuous, bounded amplitude suffices for the leading term. On a
finite ray, continuity on the closed interval alone suffices. These results
apply also to Hilbert-space- and operator-valued amplitudes.
-/
noncomputable section

namespace ABCFormal
open Set Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The cut integral after extracting the square root from the density. -/
def laplaceThreshold (f : ℝ → E) (t : ℝ) : E :=
  ∫ y : ℝ in Ioi 0, (Real.exp (-(t*y)) * Real.sqrt y) • f y

/-- The same integral restricted to a finite vertical segment. -/
def finiteThreshold (f : ℝ → E) (d t : ℝ) : E :=
  ∫ y : ℝ in Ioc 0 d, (Real.exp (-(t*y)) * Real.sqrt y) • f y

private def gammaWeight (x : ℝ) : ℝ := Real.exp (-x) * Real.sqrt x

private theorem gammaWeight_nonneg (x : ℝ) : 0 ≤ gammaWeight x :=
  mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

private theorem gammaWeight_integrable : IntegrableOn gammaWeight (Ioi 0) := by
  have hfun : gammaWeight = Twilight.laplaceWeight 1 (1/2) := by
    funext x
    simp [gammaWeight, Twilight.laplaceWeight, Real.sqrt_eq_rpow]
  rw [hfun]
  exact Twilight.laplaceWeight_integrable (tau := 1) (p := 1/2) (by norm_num) (by norm_num)

private theorem gammaWeight_mass :
    (∫ x : ℝ in Ioi 0, gammaWeight x) = Real.sqrt Real.pi / 2 := by
  simpa [gammaWeight, Twilight.laplaceWeight, Real.sqrt_eq_rpow] using
    Twilight.laplace_half_moment (tau := 1) (by norm_num)

omit [CompleteSpace E] in
/-- Exact change of scale in the Bochner integral, before passing to a limit. -/
theorem laplaceThreshold_rescale (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    (t ^ (3/2 : ℝ)) • laplaceThreshold f t =
      ∫ u : ℝ in Ioi 0, (Real.exp (-u) * Real.sqrt u) • f (u/t) := by
  let G : ℝ → E := fun u => (Real.exp (-u) * Real.sqrt u) • f (u/t)
  have hscale := integral_comp_mul_left_Ioi G 0 ht
  have hlocal : (∫ y : ℝ in Ioi 0, G (t*y)) = Real.sqrt t • laplaceThreshold f t := by
    rw [laplaceThreshold, ← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [G, Real.sqrt_mul ht.le, mul_div_cancel_left₀ _ ht.ne', smul_smul]
    congr 1
    ring
  have hr : t ^ (3/2 : ℝ) = t * Real.sqrt t := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hr, mul_smul, ← hlocal, hscale]
  simp [G, smul_smul, ht.ne']

/-- Watson's leading term, obtained by dominated convergence on the rescaled ray.
Only the behavior from the right at zero enters the coefficient. -/
theorem laplaceThreshold_limit {f : ℝ → E} {v : E} {M : ℝ}
    (hm : StronglyMeasurable f) (h0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 v))
    (hb : ∀ y : ℝ, 0 < y → ‖f y‖ ≤ M) :
    Tendsto (fun t : ℝ => (t ^ (3/2 : ℝ)) • laplaceThreshold f t)
      atTop (𝓝 ((Real.sqrt Real.pi / 2) • v)) := by
  have hw : Continuous gammaWeight := Real.continuous_exp.comp continuous_neg |>.mul Real.continuous_sqrt
  have hlim : Tendsto
      (fun t : ℝ => ∫ u : ℝ in Ioi 0, gammaWeight u • f (u/t)) atTop
      (𝓝 (∫ u : ℝ in Ioi 0, gammaWeight u • v)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => gammaWeight u * M)
    · exact Eventually.of_forall fun t =>
        (hw.stronglyMeasurable.smul
          (hm.comp_measurable (measurable_id.div_const t))).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      change 0 < u at hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gammaWeight_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hb _ (div_pos hu ht)) (gammaWeight_nonneg _)
    · exact gammaWeight_integrable.mul_const M
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      change 0 < u at hu
      have hz : Tendsto (fun t : ℝ => u/t) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := u) (f := atTop)).mul
          (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
      have hp : Tendsto (fun t : ℝ => u/t) atTop (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨hz, ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using div_pos hu ht
      exact tendsto_const_nhds.smul (h0.comp hp)
  rw [integral_smul_const, gammaWeight_mass] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (laplaceThreshold_rescale f ht).symm

/-- Finite-ray version; the amplitude can be arbitrary outside the closed
interval. This is useful even when it has singularities farther down the ray. -/
theorem finiteThreshold_limit {f : ℝ → E} {d : ℝ} (hd : 0 < d)
    (hf : ContinuousOn f (Icc 0 d)) :
    Tendsto (fun t : ℝ => (t ^ (3/2 : ℝ)) • finiteThreshold f d t)
      atTop (𝓝 ((Real.sqrt Real.pi / 2) • f 0)) := by
  let F : ℝ → E := IccExtend hd.le (fun x : Icc (0 : ℝ) d => f x)
  have hF : Continuous F := (continuousOn_iff_continuous_domRestrict.mp hf).Icc_extend'
  have hsame (x : ℝ) (hx : x ∈ Icc (0 : ℝ) d) : F x = f x :=
    IccExtend_of_mem hd.le _ hx
  have hF0 := hsame 0 (left_mem_Icc.mpr hd.le)
  let H : ℝ → E := (Iic d).indicator F
  have hH0 : Tendsto H (𝓝[>] 0) (𝓝 (f 0)) := by
    rw [← hF0]
    apply (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    have he : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < d :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)
    filter_upwards [he] with x hx
    exact (indicator_of_mem (mem_Iic.mpr hx.le) F).symm
  obtain ⟨M, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hbound (x : ℝ) (hx : 0 < x) : ‖H x‖ ≤ max M 0 := by
    by_cases hxd : x ≤ d
    · rw [show H x = f x from (indicator_of_mem (show x ∈ Iic d from hxd) F).trans
          (hsame x ⟨hx.le, hxd⟩)]
      exact (hb x ⟨hx.le, hxd⟩).trans (le_max_left _ _)
    · simp [H, indicator_of_notMem (show x ∉ Iic d from hxd)]
  have hlim := laplaceThreshold_limit (hF.stronglyMeasurable.indicator measurableSet_Iic)
    hH0 hbound
  apply hlim.congr
  intro t
  congr 1
  unfold laplaceThreshold finiteThreshold
  change (∫ x : ℝ in Ioi 0, (Real.exp (-(t*x)) * Real.sqrt x) • (Iic d).indicator F x) = _
  rw [← indicator_smul, setIntegral_indicator measurableSet_Iic]
  rw [Ioi_inter_Iic]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx =>
    congrArg (fun v : E => (Real.exp (-(t*x)) * Real.sqrt x) • v) (hsame x ⟨hx.1.le,hx.2⟩)

end ABCFormal
