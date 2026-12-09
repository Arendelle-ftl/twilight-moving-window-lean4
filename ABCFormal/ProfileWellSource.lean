import ABCFormal.ProfileIdentification
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Well-supported preparations beyond the first sine. The nonorthogonality
conditions are explicit, fixed spatial integrals and do not depend on q.
This module controls the late envelope for such a preparation. -/
noncomputable section
namespace ABCFormal.ProfileWellSource
open Complex Filter Set MeasureTheory Metric ProfileBox
open scoped Topology Interval
def transform (a : ℝ) (ψ : ℝ→ℂ) (p : ℂ) :=
  ∫ x : ℝ in (0:ℝ)..a, mode p x * ψ x

theorem projection_cont {a : ℝ} (ha : 0≤a) {f : ℂ × ℝ → ℂ} (hf : Continuous f)
    {ψ : ℝ→ℂ} (hψ : IntervalIntegrable ψ volume 0 a) :
    Continuous (fun p : ℂ => ∫ x : ℝ in (0:ℝ)..a, f (p,x)*ψ x) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨M,hM⟩ := ((isCompact_closedBall p 1).prod (isCompact_Icc (α:=ℝ) (a:=0) (b:=a))).exists_bound_of_continuousOn hf.continuousOn
  apply intervalIntegral.continuousAt_of_dominated_interval (bound:=fun x => M*‖ψ x‖)
  · filter_upwards with w
    rw [uIoc_of_le ha]
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hψ.1.aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds p (by norm_num : 0<(1:ℝ))] with w hw
    filter_upwards with x hx
    rw [uIoc_of_le ha] at hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (w,x) ⟨hw,hx.1.le,hx.2⟩) (norm_nonneg _)
  · exact hψ.norm.const_mul M
  · filter_upwards with x _
    exact ((hf.comp (continuous_id.prodMk continuous_const)).continuousAt).mul continuousAt_const

theorem transform_cont {a : ℝ} (ha : 0≤a) {ψ : ℝ→ℂ} (hψ : IntervalIntegrable ψ volume 0 a) :
    Continuous (transform a ψ) := projection_cont ha mode_joint hψ

theorem positive_overlaps {a : ℝ} (ha : 0<a) {ψ : ℝ→ℝ} (hψ : Continuous ψ)
    (hn : ∀ x∈Icc 0 a, 0≤ψ x) (hp : ∃ x∈Ioo 0 a, 0<ψ x) :
    0<(transform a (fun x => (ψ x:ℂ)) 0).re ∧
    0<(transform a (fun x => (ψ x:ℂ)) (freq a)).re := by
  have h0 (w : ℝ→ℝ) (hw : Continuous w) (hnw : ∀ x∈Icc 0 a, 0≤w x)
      (hpw : ∀ x∈Ioo 0 a, 0<w x) : 0<∫ x in (0:ℝ)..a, w x*ψ x := by
    apply intervalIntegral.integral_pos ha (hw.mul hψ).continuousOn
    · intro x hx
      exact mul_nonneg (hnw x ⟨hx.1.le,hx.2⟩) (hn x ⟨hx.1.le,hx.2⟩)
    · obtain ⟨x,hx,hxψ⟩ := hp
      exact ⟨x,⟨hx.1.le,hx.2.le⟩,mul_pos (hpw x hx) hxψ⟩
  constructor
  · simpa [transform,mode_zero,←Complex.ofReal_mul,intervalIntegral.integral_ofReal] using
      h0 id continuous_id (fun _ hx => hx.1) (fun _ hx => hx.1)
  · have hn' (x : ℝ) (hx : x∈Icc 0 a) : 0≤box a x /scale a := by
      apply div_nonneg _ (scale_pos ha).le
      apply mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (freq_pos ha).le hx.1) _)
      rw [← freq_mul ha]
      exact mul_le_mul_of_nonneg_left hx.2 (freq_pos ha).le
    have hp' (x : ℝ) (hx : x∈Ioo 0 a) : 0<box a x/scale a := by
      apply div_pos _ (scale_pos ha)
      apply mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos (freq_pos ha) hx.1) _)
      rw [← freq_mul ha]
      exact mul_lt_mul_of_pos_left hx.2 (freq_pos ha)
    simp only [transform,mode_at_frequency ha,← Complex.ofReal_mul,intervalIntegral.integral_ofReal,Complex.ofReal_re]
    exact
      h0 _ ((continuous_box a).div_const _) hn' hp'

/-- Each hypothesis on the initial preparation is a fixed physical overlap.
The choice of the common resonance, its width and the suppression by the
barrier at threshold are all determined by the potential. -/
theorem well_supported_twilight (B : ProfileModel.Barrier) {ψ : ℝ→ℂ}
    (hψ : IntervalIntegrable ψ volume 0 B.a)
    (h0 : transform B.a ψ 0≠0) (h1 : transform B.a ψ (freq B.a)≠0) :
    ∃ P : ℝ→ℂ, B.GroundPole P ∧
    Tendsto (fun q => B.twilight P (fun _ => transform B.a ψ) q/B.action q) atTop (𝓝 10) ∧
    Tendsto (fun q => B.twilight P (fun _ => transform B.a ψ) q/B.resonanceAction P q) atTop (𝓝 10) := by
  obtain ⟨P,hp⟩ := B.exists_ground_pole
  have h := ((transform_cont B.well_pos.le hψ).continuousAt.tendsto.comp hp.near).norm.div_const
    ‖transform B.a ψ 0‖
  exact ⟨P,hp,(B.source_twilight hp (fun _ => transform B.a ψ)
    (div_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h0)) h).2⟩

/-- Nonnegative continuous preparations that are nonzero anywhere in the
interior pass both overlap tests for the spatial well observable. -/
theorem positive_well_twilight (B : ProfileModel.Barrier) {ψ : ℝ→ℝ} (hψ : Continuous ψ)
    (hn : ∀ x∈Icc 0 B.a, 0≤ψ x) (hp : ∃ x∈Ioo 0 B.a, 0<ψ x) :
    ∃ P : ℝ→ℂ, B.GroundPole P ∧
      Tendsto (fun q => B.twilight P (fun _ => transform B.a (fun x => (ψ x:ℂ))) q /
        B.resonanceAction P q) atTop (𝓝 10) := by
  obtain ⟨ht,hr⟩ := positive_overlaps B.well_pos hψ hn hp
  have nz {z : ℂ} (hz : 0<z.re) : z≠0 := fun h => by simp [h] at hz
  obtain ⟨P,hP,_,hX⟩ := well_supported_twilight B
    ((Complex.continuous_ofReal.comp hψ).intervalIntegrable 0 B.a) (nz ht) (nz hr)
  exact ⟨P,hP,hX⟩

end ABCFormal.ProfileWellSource
