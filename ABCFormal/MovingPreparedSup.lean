import ABCFormal.MovingProbabilityPrepared
import ABCFormal.MovingWindowSup

noncomputable section
namespace ABCFormal.MovingProbabilityPrepared
open Set Filter MeasureTheory ProfileModel ProfileBox MovingWindow MovingProbabilityWindow
open scoped Topology Interval

/-- Supremum of the error in the well wave, divided by the threshold norm. -/
theorem wave_sup (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) {U : ℝ→ℝ→ℝ→ℂ}
    {J : ℝ→ℂ→ℂ} {A : ℝ→ℝ→ℂ→ℂ} (hw : WaveBound B P U J A) :
    Tendsto (windowSup (InWindow B P)
      (fun q t => errorNorm B.a (fun x => U q x t) (fun x => mainTerm B P J A q x t))
      (fun q t => B.tailNorm J q*t^(-(3/2):ℝ))) atTop (𝓝 0) := by
  apply (sup_of_estimate _ _ hw).2
  · exact .of_forall fun _ _ _ => Real.sqrt_nonneg _
  · filter_upwards [window_pos_eventually B hP] with q hq t ht
    have hE : 0≤B.endpointWeight := by
      unfold Barrier.endpointWeight size
      positivity
    apply mul_nonneg _ (Real.rpow_nonneg (hq t ht).le _)
    exact div_nonneg (mul_nonneg hE (norm_nonneg _)) (sq_nonneg _)

/-- Supremum of the error in the measured probability, divided by the
probability of the coherent pole-plus-threshold state. -/
theorem probability_sup (B : Barrier) {P : ℝ→ℂ} {U : ℝ→ℝ→ℝ→ℂ}
    {J : ℝ→ℂ→ℂ} {A : ℝ→ℝ→ℂ→ℂ} (h : ProbabilityBound B P U J A) :
    let exactProb := fun q t => wellProbability B.a (fun x => U q x t)
    let mainProb := fun q t => wellProbability B.a (fun x => mainTerm B P J A q x t)
    Tendsto (windowSup (InWindow B P) (fun q t => |exactProb q t-mainProb q t|) mainProb)
      atTop (𝓝 0) := by
  apply (sup_of_estimate _ _ h).2
  · exact .of_forall fun _ _ _ => abs_nonneg _
  · exact .of_forall fun _ _ _ => intervalIntegral.integral_nonneg B.well_pos.le (fun _ _ => sq_nonneg _)

end ABCFormal.MovingProbabilityPrepared
