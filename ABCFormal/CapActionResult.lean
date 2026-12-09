import ABCFormal.ResonanceAction
import ABCFormal.CapScalarResult

/-! Scalar survival of the complete capped first state of A/B, in units of
the WKB action at the real part of the same simple pole energy. -/
noncomputable section
namespace ABCFormal.CapWave
open Filter Real Twilight
open scoped Topology

theorem capped_survival_resonance_action {s L : ℝ} (hs : 0≤s) (hL : 0<L) :
    ∃ k : ℝ→ℂ, Tendsto k atTop (𝓝 (π:ℂ)) ∧
    (∀ᶠ b in atTop, Tendsto (fun t : ℂ => (k b^2-t^2)*capJump s b L (capA s b) (capK s b) t)
      (𝓝[≠] (k b)) (𝓝 (cappedResidue s L b (k b)))) ∧
    Tendsto (fun b => cappedResidue s L b (k b)) atTop (𝓝 1) ∧
    Tendsto (fun b : ℝ => Action.lateRoot (Action.balanceData ‖cappedResidue s L b (k b)‖
      ‖fourierLead (capSurvivalFactor s b L (capA s b) (capK s b) 0)‖ (outgoingEnergyWidth (k b))) /
      (sqrt (b^2-((k b)^2).re-s^2)*L)) atTop (𝓝 10) := by
  obtain ⟨k,hk,hr,hw,hx⟩ := physical_capped_scalar_twilight hs hL
  exact ⟨k,hk,hr,hw,square_resonance_action_scale hL hk hx⟩
end ABCFormal.CapWave
