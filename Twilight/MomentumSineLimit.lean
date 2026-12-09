import Twilight.ResonanceLocation
import Twilight.UniformThresholdAnalytic
import Twilight.FixedModeRoots

noncomputable section
open Filter
open scoped Topology
namespace Twilight

theorem tendsto_rightBarrierRoot_gap {z : ℝ → ℂ} {a : ℂ}
    (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun q : ℝ => rightBarrierRoot q (z q) - (q : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : Tendsto (fun q : ℝ => ‖z q‖ ^ 2 / q) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (hz.norm.pow 2).mul
      (tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  exact rightBarrierRoot_gap hq (z q)

theorem tendsto_complex_inv_height :
    Tendsto (fun q : ℝ => 1 / (q : ℂ)) atTop (𝓝 0) := by
  have h := Complex.continuous_ofReal.tendsto 0 |>.comp
    (tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0))
  simpa [Function.comp_def, Complex.ofReal_inv] using h

theorem tendsto_rightBarrierRoot_ratio {z : ℝ → ℂ} {a : ℂ}
    (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun q : ℝ => rightBarrierRoot q (z q) / (q : ℂ)) atTop (𝓝 1) := by
  have hg := (tendsto_rightBarrierRoot_gap hz).mul tendsto_complex_inv_height
  have hh := hg.add_const 1
  simp only [zero_mul, zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  field_simp; ring

theorem tendsto_momentum_over_rightBarrierRoot {z : ℝ → ℂ} {a : ℂ}
    (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun q : ℝ => z q / rightBarrierRoot q (z q)) atTop (𝓝 0) := by
  have hnum : Tendsto (fun q : ℝ => z q / (q : ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hz.mul tendsto_complex_inv_height
  have h := hnum.div (tendsto_rightBarrierRoot_ratio hz) (by norm_num : (1 : ℂ) ≠ 0)
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  exact div_div_div_cancel_right₀ hqc _ _

/-- The decaying barrier exponential vanishes on every bounded momentum branch. -/
theorem tendsto_rightBarrierRoot_exp_neg {z : ℝ → ℂ} {a : ℂ} {ell : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hell : 0 < ell) :
    Tendsto (fun q : ℝ => Complex.exp (-2 * rightBarrierRoot q (z q) * (ell : ℂ)))
      atTop (𝓝 0) := by
  have he : Tendsto (fun q : ℝ => Complex.exp (-2 * (ell : ℂ) * q)) atTop (𝓝 0) := by
    exact (continuous_snd.tendsto (0 : ℂ × ℂ)).comp (physical_parameters_tendsto hell)
  have hg := (tendsto_rightBarrierRoot_gap hz).const_mul (-2 * (ell : ℂ))
  have hc : Tendsto (fun q : ℝ => Complex.exp
      (-2 * (ell : ℂ) * (rightBarrierRoot q (z q) - (q : ℂ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp hg
  have h := he.mul hc
  simp only [zero_mul] at h
  apply h.congr'
  exact Eventually.of_forall fun q => by
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    ring

/-- Exact interface normalization, with the removable quotient evaluated away from K=0. -/
theorem interfaceValue_exp_normalized {k K : ℂ} (ell : ℂ) (hK : K ≠ 0) :
    Complex.exp (-(K * ell)) * interfaceValue k K ell =
      ((1 - Complex.I * k / K) + (1 + Complex.I * k / K) *
        Complex.exp (-2 * K * ell)) / 2 := by
  simp only [interfaceValue, sinhOverK, ite_eq_right hK, Complex.cosh, Complex.sinh]
  have he : Complex.exp (-(K * ell)) * Complex.exp (K * ell) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have he2 : Complex.exp (-2 * K * ell) = Complex.exp (-(K * ell)) ^ 2 := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  rw [he2]
  field_simp
  linear_combination (K - Complex.I * k) * he

/-- The outgoing solution at the left interface has its actual growing amplitude. -/
theorem tendsto_normalized_interfaceValue {z : ℝ → ℂ} {a : ℂ} {ell : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hell : 0 < ell) :
    Tendsto (fun q : ℝ => Complex.exp (-(q : ℂ) * (ell : ℂ)) *
      interfaceValue (z q) (rightBarrierRoot q (z q)) (ell : ℂ))
      atTop (𝓝 (1 / 2 : ℂ)) := by
  have hk := tendsto_momentum_over_rightBarrierRoot hz
  have he := tendsto_rightBarrierRoot_exp_neg hz hell
  have hlin : Tendsto (fun q : ℝ => Complex.I * z q / rightBarrierRoot q (z q))
      atTop (𝓝 0) := by simpa [mul_div_assoc] using hk.const_mul Complex.I
  have hmain : Tendsto (fun q : ℝ =>
      ((1 - Complex.I * z q / rightBarrierRoot q (z q)) +
        (1 + Complex.I * z q / rightBarrierRoot q (z q)) *
          Complex.exp (-2 * rightBarrierRoot q (z q) * (ell : ℂ))) / 2)
      atTop (𝓝 (1 / 2 : ℂ)) := by
    convert ((tendsto_const_nhds.sub hlin).add
      ((tendsto_const_nhds.add hlin).mul he)).div_const 2 using 1; norm_num
  have hcorr : Tendsto (fun q : ℝ => Complex.exp
      ((rightBarrierRoot q (z q) - (q : ℂ)) * (ell : ℂ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_rightBarrierRoot_gap hz).mul_const (ell : ℂ))
  have hKratio := tendsto_rightBarrierRoot_ratio hz
  have hKnon : ∀ᶠ q : ℝ in atTop, rightBarrierRoot q (z q) ≠ 0 := by
    have hn := hKratio.eventually_ne (by norm_num : (1 : ℂ) ≠ 0)
    filter_upwards [hn] with q hq
    exact fun h => hq (by rw [h, zero_div])
  have h := hcorr.mul hmain
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [hKnon] with q hq
  rw [← interfaceValue_exp_normalized (ell : ℂ) hq, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

end Twilight
