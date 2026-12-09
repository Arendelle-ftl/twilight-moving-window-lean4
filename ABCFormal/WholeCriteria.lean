import ABCFormal.WholeRay
import ABCFormal.Criteria

/-! Whole-ray rank-one threshold law, nonvanishing and late-envelope criterion. -/
noncomputable section
namespace ABCFormal.Criteria
open Filter Set MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Each integral is taken over the entire downward ray. The global hypothesis
is absolute integrability beyond a fixed local segment at a single time for
each potential; it need not hold uniformly along the family. The two action
limits concern a separate large-barrier limit. -/
theorem whole_ray_twilight {ι : Type*} {l : Filter ι} {δ t₀ a γ S : ι → ℝ}
    {fp fm overlap : ι → ℝ → ℂ} {u : ι → ℝ → E}
    (hδ : ∀ i, 0<δ i)
    (hregular : ∀ i, ContinuousOn (factor (fp i) (fm i) (overlap i) (u i)) (Icc 0 (δ i)))
    (hremote : ∀ i, IntegrableOn (weightedCut (factor (fp i) (fm i) (overlap i) (u i)) (t₀ i)) (Ioi (δ i)))
    (hF : ∀ i, fp i 0 ≠ 0 ∧ fm i 0 ≠ 0)
    (hS : Tendsto S l atTop) (hwidth : Tendsto (fun i => Real.log (1/γ i)/S i) l (𝓝 2)) :
    let T := fun i => leading (fp i) (fm i) (overlap i) (u i)
    (∀ i, Tendsto (fun t : ℝ => t^(3/2:ℝ) • laplaceThreshold (factor (fp i) (fm i) (overlap i) (u i)) t)
      atTop (𝓝 (T i))) ∧
    (∀ i, T i ≠ 0 ↔ overlap i 0 ≠ 0 ∧ u i 0 ≠ 0) ∧
    (Tendsto (fun i => Action.lateRoot (Action.balanceData (a i) ‖T i‖ (γ i))/S i) l (𝓝 10) ↔
      Tendsto (fun i => Real.log (a i/‖T i‖)/S i) l (𝓝 2)) := by
  exact ⟨fun i => whole_cut_of_local_continuity (hδ i) (hregular i) (hremote i),
    fun i => leading_ne_zero_iff (hF i).1 (hF i).2, Action.coefficient_ten_iff hS hwidth⟩

end ABCFormal.Criteria
