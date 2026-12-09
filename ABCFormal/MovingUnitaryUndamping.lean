import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fourier inversion from locally bounded boundary values of damped transforms.
A compactly supported smooth frequency cutoff localizes the boundary limit.
After Fourier transformation it is an integrable approximate identity in time.
The time functions are only assumed uniformly bounded, not in the domain of
any unbounded Hamiltonian. -/

set_option maxHeartbeats 1100000
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology FourierTransform SchwartzMap ContDiff
namespace ABCFormal.MovingFourier

private def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private def cutoff : SchwartzMap ℝ ℂ where
  toFun x := (bump x : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp bump.contDiff
  decay' k n := by
    let f := fun x : ℝ => (bump x : ℂ)
    have hs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp bump.contDiff
    have hc : HasCompactSupport f := bump.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
    have hd := (hc.iteratedFDeriv (𝕜 := ℝ) n).norm
    have hcs : HasCompactSupport (fun x : ℝ => ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖) :=
      hd.mul_left
    have hct : Continuous (fun x : ℝ => ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖) :=
      (continuous_norm.pow _).mul ((hs.continuous_iteratedFDeriv (m := n) (mod_cast le_top)).norm)
    obtain ⟨C, hC⟩ := hct.bounded_above_of_compact_support hcs
    refine ⟨C, fun x => ?_⟩
    exact (le_abs_self _).trans (hC x)

private theorem cutoff_zero : cutoff 0 = 1 := by
  change ((bump 0 : ℝ) : ℂ) = 1
  rw [bump.one_of_mem_closedBall (by simpa using bump.rIn_pos.le)]
  norm_num

private theorem cutoff_bound (x : ℝ) : ‖cutoff x‖ ≤ 1 := by
  change ‖((bump x : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
  exact bump.le_one

private theorem cutoff_out {x : ℝ} (hx : 2 ≤ |x|) : cutoff x = 0 := by
  change ((bump x : ℝ) : ℂ) = 0
  rw [bump.zero_of_le_dist (by simpa [bump, Real.dist_eq] using hx)]
  norm_num

private def kernel : ℝ → ℂ := 𝓕 (cutoff : ℝ → ℂ)

private theorem kernel_integrable : Integrable kernel :=
  (SchwartzMap.fourierTransformCLM ℂ cutoff).integrable

private theorem kernel_continuous : Continuous kernel :=
  (SchwartzMap.fourierTransformCLM ℂ cutoff).continuous

private theorem kernel_mass : (∫ s : ℝ, kernel s) = 1 := by
  have h := cutoff.integrable.fourierInv_fourier_eq kernel_integrable (cutoff.continuous.continuousAt (x := 0))
  rw [Real.fourierInv_eq_fourier_neg, neg_zero,
    Real.fourier_real_eq_integral_exp_smul] at h
  simpa [kernel, cutoff_zero] using h

def phase (w t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * w * t : ℝ) * Complex.I)

private theorem norm_phase (w t : ℝ) : ‖phase w t‖ = 1 := by simp [phase, Complex.norm_exp]

/-- Fourier transform after translating and rescaling time. -/
private theorem fourier_translate_scale (F : ℝ → ℂ) (t n w : ℝ) (hn : 0 < n) :
    𝓕 (fun s : ℝ => F (t + n⁻¹*s)) w =
      (n : ℂ) * phase (n*w) t * 𝓕 F (n*w) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  let G := fun x : ℝ => Complex.exp ((-2 * Real.pi * x * (n*w) : ℝ) * Complex.I) * F x
  have he (s : ℝ) : Complex.exp ((-2 * Real.pi * s * w : ℝ) * Complex.I) • F (t+n⁻¹*s) =
      phase (n*w) t * G (t+n⁻¹*s) := by
    dsimp [G, phase]
    rw [← mul_assoc, ← Complex.exp_add]
    change Complex.exp _ * _ = Complex.exp _ * _
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hn.ne']; ring
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_mul_left (fun y : ℝ => G (t+y)) n,
    abs_of_pos hn, integral_add_left_eq_self, Complex.real_smul]
  change _ = _ * ∫ x : ℝ, G x
  ring

private theorem cutoff_pair (F : ℝ → ℂ) (hF : Integrable F) (t n : ℝ) (hn : 0 < n) :
    (∫ s : ℝ, kernel s * F (t+n⁻¹*s)) =
      ∫ w : ℝ, cutoff w * ((n : ℂ) * phase (n*w) t * 𝓕 F (n*w)) := by
  let G := fun s : ℝ => F (t+n⁻¹*s)
  have hi : Integrable G := (hF.comp_add_left t).comp_mul_left' (inv_ne_zero hn.ne')
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner cutoff.integrable hi
  change (∫ s : ℝ, kernel s * G s) = _
  calc
    _ = ∫ w : ℝ, cutoff w * 𝓕 G w := by
      change (∫ s : ℝ, VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) cutoff s * G s) =
        ∫ w : ℝ, cutoff w * VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) G w
      simpa only [flip_innerₗ, smul_eq_mul] using h
    _ = _ := by simp only [G, fourier_translate_scale F t n _ hn]

/-- A sequence of bounded, integrable time functions may converge pointwise
to a nonintegrable evolution. Pointwise convergence of their Fourier
transforms to an L¹ density, with uniform bounds on each compact frequency
interval, determines that evolution at every continuity point. -/
theorem inversion_of_local_boundary
    (F : ℕ → ℝ → ℂ) (H ρ : ℝ → ℂ) (C : ℝ)
    (hF : ∀ j, Continuous (F j)) (hi : ∀ j, Integrable (F j))
    (hbound : ∀ j t, ‖F j t‖ ≤ C) (hH : Continuous H)
    (hlim : ∀ t, Tendsto (fun j => F j t) atTop (𝓝 (H t)))
    (hρ : Integrable ρ)
    (hcompact : ∀ R : ℝ, ∃ M : ℝ, ∀ᶠ j in atTop, ∀ w : ℝ, |w| ≤ R → ‖𝓕 (F j) w‖ ≤ M)
    (hboundary : ∀ w, Tendsto (fun j => 𝓕 (F j) w) atTop (𝓝 (ρ w))) (t : ℝ) :
    H t = ∫ w : ℝ, phase w t * ρ w := by
  have hHbound (x : ℝ) := le_of_tendsto (hlim x).norm (Eventually.of_forall fun j => hbound j x)
  have hcut (n : ℝ) (hn : 0<n) :
      (∫ s : ℝ, kernel s * H (t+n⁻¹*s)) =
        ∫ w : ℝ, cutoff (n⁻¹*w) * (phase w t * ρ w) := by
    have hL := tendsto_integral_of_dominated_convergence (fun s : ℝ => ‖kernel s‖ * C)
      (fun j => (kernel_continuous.mul ((hF j).comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (kernel_integrable.norm.mul_const C)
      (fun j => ae_of_all _ fun s => by
        change ‖kernel s * F j (t + n⁻¹ * s)‖ ≤ ‖kernel s‖ * C
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound _ _) (norm_nonneg _))
      (ae_of_all _ fun s => (hlim (t+n⁻¹*s)).const_mul (kernel s))
    obtain ⟨M,hM⟩ := hcompact (2*n)
    have hR : Tendsto (fun j : ℕ => ∫ w : ℝ,
        cutoff w * ((n : ℂ) * phase (n*w) t * 𝓕 (F j) (n*w))) atTop
        (𝓝 (∫ w : ℝ, cutoff w * ((n : ℂ) * phase (n*w) t * ρ (n*w)))) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun w : ℝ => ‖cutoff w‖ * (n * |M|))
      · apply Eventually.of_forall
        intro j
        have hj : Continuous (𝓕 (F j)) := VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner (hi j)
        exact (cutoff.continuous.mul ((continuous_const.mul (by unfold phase; fun_prop)).mul
          (hj.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
      · filter_upwards [hM] with j hj
        apply ae_of_all
        intro w
        by_cases hw : 2 ≤ |w|
        · simp [cutoff_out hw]
        · simp only [norm_mul, norm_phase, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, mul_one]
          gcongr
          apply (hj _ ?_).trans (le_abs_self M)
          rw [abs_mul, abs_of_pos hn]
          nlinarith [lt_of_not_ge hw]
      · exact cutoff.integrable.norm.mul_const _
      · exact ae_of_all _ fun w => ((hboundary (n*w)).const_mul _).const_mul _
    have he := tendsto_nhds_unique (hL.congr fun j => cutoff_pair (F j) (hi j) t n hn) hR
    rw [he]
    let G := fun w : ℝ => cutoff (n⁻¹ * w) * (phase w t * ρ w)
    calc
      _ = (n : ℂ) * ∫ w : ℝ, G (n*w) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun w => by
          dsimp [G]
          rw [inv_mul_cancel_left₀ hn.ne']
          ring
      _ = _ := by
        rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hn), Complex.real_smul]
        change _ = ∫ w : ℝ, G w
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
  have hL : Tendsto (fun n : ℝ => ∫ s : ℝ, kernel s * H (t+n⁻¹*s))
      atTop (𝓝 ((∫ s : ℝ, kernel s) * H t)) := by
    rw [← integral_mul_const]
    apply tendsto_integral_filter_of_dominated_convergence (fun s : ℝ => ‖kernel s‖ * C)
    · exact Eventually.of_forall fun n => (kernel_continuous.mul (hH.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun s => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hHbound _) (norm_nonneg _)
    · exact kernel_integrable.norm.mul_const _
    · apply ae_of_all
      intro s
      exact ((hH.continuousAt.tendsto.comp (by simpa using
        (tendsto_inv_atTop_zero.mul_const s).const_add t)).const_mul _)
  have hR : Tendsto (fun n : ℝ => ∫ w : ℝ, cutoff (n⁻¹*w) * (phase w t * ρ w))
      atTop (𝓝 (∫ w : ℝ, phase w t * ρ w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w : ℝ => ‖ρ w‖)
    · exact Eventually.of_forall fun n => (cutoff.continuous.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
          ((show Continuous (fun w => phase w t) by unfold phase; fun_prop).aestronglyMeasurable.mul hρ.1)
    · exact Eventually.of_forall fun n => ae_of_all _ fun w => by
        simp only [norm_mul, norm_phase, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_bound _)
    · exact hρ.norm
    · apply ae_of_all
      intro w
      have h := (cutoff.continuous.continuousAt (x:=0)).tendsto.comp
        (show Tendsto (fun n : ℝ => n⁻¹*w) atTop (𝓝 0) by simpa using tendsto_inv_atTop_zero.mul_const w)
      simpa [cutoff_zero] using h.mul_const (phase w t * ρ w)
  simpa only [kernel_mass, one_mul] using
    tendsto_nhds_unique (hL.congr' ((eventually_gt_atTop (0 : ℝ)).mono hcut)) hR

end ABCFormal.MovingFourier
