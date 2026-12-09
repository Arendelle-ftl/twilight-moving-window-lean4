import ABCFormal.Threshold
import ABCFormal.PoschlPrepared

/-! Local-to-global Watson asymptotics on an unbounded downward energy ray.
A single time at which the weighted tail is Bochner integrable suffices.
The tail can be unbounded. No continuation through poles is assumed. -/
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace ABCFormal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def weightedCut (f : ℝ → E) (t y : ℝ) : E := (exp (-(t*y))*sqrt y) • f y

omit [CompleteSpace E] in
private theorem shift_weight (f : ℝ→E) (t t₀ y : ℝ) :
    weightedCut f t y = exp (-((t-t₀)*y)) • weightedCut f t₀ y := by
  unfold weightedCut; rw [smul_smul,← mul_assoc,← exp_add]; congr 3; ring

omit [CompleteSpace E] in
private theorem shift_integrable {f : ℝ→E} {t₀ t d : ℝ} (ht : t₀≤t)
    (hi : IntegrableOn (weightedCut f t₀) (Ioi d)) : IntegrableOn (weightedCut f t) (Ioi d) := by
  have hm : Continuous (fun y : ℝ => exp (-((t-t₀)*y))) := by fun_prop
  have hb : ∀ᵐ y ∂volume.restrict (Ioi d),
      ‖weightedCut f t y‖ ≤ exp (-((t-t₀)*d))*‖weightedCut f t₀ y‖ := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
    rw [shift_weight f t t₀ y,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left hy.le (sub_nonneg.mpr ht))
  apply (hi.norm.const_mul (exp (-((t-t₀)*d)))).mono' _ hb
  exact ((hm.aestronglyMeasurable.smul hi.aestronglyMeasurable).congr
    (Eventually.of_forall (fun y => (shift_weight f t t₀ y).symm)))

omit [CompleteSpace E] in
/-- Exponential estimate for the discarded tail at every later time. -/
theorem remote_cut_bound {f : ℝ→E} {t₀ t d : ℝ} (ht : t₀≤t)
    (hi : IntegrableOn (weightedCut f t₀) (Ioi d)) :
    ‖∫ y in Ioi d, weightedCut f t y‖ ≤ exp (-((t-t₀)*d))*(∫ y in Ioi d, ‖weightedCut f t₀ y‖) := by
  rw [← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (shift_integrable ht hi).norm (hi.norm.const_mul _)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  rw [shift_weight f t t₀ y,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left hy.le (sub_nonneg.mpr ht)))) (norm_nonneg _)

omit [CompleteSpace E] in
/-- The contribution of y>d vanishes even after multiplication by any fixed
real power of time. -/
theorem remote_cut_negligible {f : ℝ→E} {t₀ d : ℝ} (hd : 0<d)
    (hi : IntegrableOn (weightedCut f t₀) (Ioi d)) (k : ℝ) :
    Tendsto (fun t:ℝ => t^k • (∫ y in Ioi d, weightedCut f t y)) atTop (𝓝 0) := by
  let C := exp (t₀*d)*(∫ y in Ioi d, ‖weightedCut f t₀ y‖)
  apply squeeze_zero_norm' (a:=fun t : ℝ => (t^k*exp (-d*t))*C)
  · filter_upwards [eventually_ge_atTop t₀,eventually_gt_atTop (0:ℝ)] with t ht ht'
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht'.le _)]
    calc _ ≤ t^k*(exp (-((t-t₀)*d)) * ∫ y in Ioi d, ‖weightedCut f t₀ y‖) :=
              mul_le_mul_of_nonneg_left (remote_cut_bound ht hi) (Real.rpow_nonneg ht'.le _)
         _ = _ := by unfold C; rw [show -((t-t₀)*d)= -d*t+t₀*d by ring, exp_add]; ring
  · simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k d hd).mul_const C

omit [CompleteSpace E] in
/-- Any verified local limit extends to the whole ray if its weighted
integrand was integrable at one time. -/
theorem whole_cut_of_segment {f : ℝ→E} {t₀ d : ℝ} {v : E} (hd : 0<d)
    (hi : IntegrableOn (weightedCut f t₀) (Ioi 0))
    (hl : Tendsto (fun t:ℝ => t^(3/2:ℝ) • finiteThreshold f d t) atTop (𝓝 v)) :
    Tendsto (fun t:ℝ => t^(3/2:ℝ) • laplaceThreshold f t) atTop (𝓝 v) := by
  have hh := hl.add (remote_cut_negligible hd (hi.mono_set (Ioi_subset_Ioi hd.le)) (3/2:ℝ))
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hti := shift_integrable ht hi
  rw [← smul_add]; congr 1
  change (∫ y in Ioc 0 d, weightedCut f t y)+(∫ y in Ioi d, weightedCut f t y)=∫ y in Ioi 0, weightedCut f t y
  rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hti.mono_set Ioc_subset_Ioi_self)
    (hti.mono_set (Ioi_subset_Ioi hd.le)),Ioc_union_Ioi_eq_Ioi hd.le]

/-- Continuity is needed only near the endpoint; the one-time integrability
assumption is needed only outside that neighborhood. -/
theorem whole_cut_of_local_continuity {f : ℝ→E} {t₀ d : ℝ} (hd : 0<d)
    (hloc : ContinuousOn f (Icc 0 d)) (hrest : IntegrableOn (weightedCut f t₀) (Ioi d)) :
    Tendsto (fun t:ℝ => t^(3/2:ℝ) • laplaceThreshold f t) atTop (𝓝 ((sqrt π/2) • f 0)) := by
  have hsc : Continuous (fun y : ℝ => exp (-(t₀*y))*sqrt y) := by fun_prop
  have hlocI := (hsc.continuousOn.smul hloc).intervalIntegrable_of_Icc hd.le (μ:=volume)
  have hi : IntegrableOn (weightedCut f t₀) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hd.le,integrableOn_union]
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mp hlocI,hrest⟩
  exact whole_cut_of_segment hd hi (finiteThreshold_limit hd hloc)

namespace PoschlSeries

end PoschlSeries
end ABCFormal
