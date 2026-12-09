import Mathlib.Analysis.SpecialFunctions.Sqrt
import Twilight.ActionGap

/-!
# Exact imaginary part of the first resonance displacement coefficient

The complex coefficient is the explicit first-order expression in the
matching-root expansion. Its imaginary part and the corresponding linearized
energy width are computed rather than stipulated. Identification with an
actual resonance and control of its Taylor remainder are separate results.
-/

noncomputable section
namespace Twilight
open Filter
open scoped Topology

/-- A totalized version of the already constructed first real reference root.
Its value at nonpositive `q` is irrelevant to the large-q limit. -/
def asymptoticReferenceRoot (q : ℝ) : ℝ :=
  if hq : 0 < q then firstReferenceRoot q hq else 0

theorem asymptoticReferenceRoot_spec {q : ℝ} (hq : 0 < q) :
    asymptoticReferenceRoot q ∈ Set.Ioo 0 Real.pi ∧
      referencePhase q (asymptoticReferenceRoot q) = Real.pi := by
  simpa only [asymptoticReferenceRoot, dite_eq_left hq] using firstReferenceRoot_spec hq

theorem tendsto_asymptoticReferenceRoot :
    Tendsto asymptoticReferenceRoot atTop (𝓝 Real.pi) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have hlim : Tendsto (fun q : ℝ => (Real.pi ^ 2 / 2) / q) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0)).const_mul
        (Real.pi ^ 2 * (2 : ℝ)⁻¹)
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hlim
  filter_upwards [eventually_ge_atTop Real.pi] with q hq
  have hqp := Real.pi_pos.trans_le hq
  have hs := asymptoticReferenceRoot_spec hqp
  have hb := referenceRoot_distance_bound hqp hs.1.1 (hs.1.2.le.trans hq) hs.2
  rw [Real.dist_eq, abs_of_nonpos (by linarith : asymptoticReferenceRoot q - Real.pi ≤ 0)]
  convert hb.2 using 1 <;> ring

theorem barrierMomentum_ratio_eq {q : ℝ} (k : ℝ) (hq : 0 < q) :
    barrierMomentum q k / q = Real.sqrt (1 - (k / q) ^ 2) := by
  have hid : 1 - (k / q) ^ 2 = (q ^ 2 - k ^ 2) / q ^ 2 := by field_simp
  rw [hid, Real.sqrt_div' _ (sq_nonneg q), Real.sqrt_sq hq.le]
  rfl

theorem tendsto_barrierMomentum_reference_ratio :
    Tendsto (fun q : ℝ => barrierMomentum q (asymptoticReferenceRoot q) / q)
      atTop (𝓝 1) := by
  have hi : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hk : Tendsto (fun q : ℝ => asymptoticReferenceRoot q / q) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_asymptoticReferenceRoot.mul hi
  have hr : Tendsto (fun q : ℝ => Real.sqrt (1 - (asymptoticReferenceRoot q / q) ^ 2))
      atTop (𝓝 1) := by
    have hin : Tendsto (fun q : ℝ => 1 - (asymptoticReferenceRoot q / q) ^ 2)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ))
        atTop (𝓝 1)).sub (hk.pow 2)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hin
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  exact (barrierMomentum_ratio_eq _ hq).symm

end Twilight
