import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The one-dimensional Lebesgue differentiation theorem applied to the
left and right difference quotients of the potential primitive. -/

open Filter Set MeasureTheory
open scoped Topology
namespace ABCFormal.MeasurablePotential

theorem ae_hasDerivAt_primitive {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) (a : ℝ) :
    ∀ᵐ x, HasDerivAt (fun t : ℝ => ∫ u in a..t, V u) (V x) x := by
  have hint (b c : ℝ) : IntervalIntegrable V volume b c := by
    rw [intervalIntegrable_iff]
    exact (hV.integrableOn_isCompact isCompact_uIcc).mono_set Ioc_subset_Icc_self
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average hV]
    with x hx
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  constructor
  · apply (hx.comp (Real.tendsto_Icc_vitaliFamily_left x)).congr'
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    simp only [Function.comp_apply, setAverage_eq, Real.volume_real_Icc_of_le hy.le,
      smul_eq_mul, intervalIntegral.integral_interval_sub_left (hint a y) (hint a x),
      intervalIntegral.integral_of_ge hy.le, integral_Icc_eq_integral_Ioc]
    rw [← neg_sub x y, div_neg, neg_div, neg_neg, div_eq_inv_mul]
  · apply (hx.comp (Real.tendsto_Icc_vitaliFamily_right x)).congr'
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    simp only [Function.comp_apply, setAverage_eq, Real.volume_real_Icc_of_le hy.le,
      smul_eq_mul, intervalIntegral.integral_interval_sub_left (hint a y) (hint a x),
      intervalIntegral.integral_of_le hy.le, integral_Icc_eq_integral_Ioc, div_eq_inv_mul]
end ABCFormal.MeasurablePotential
