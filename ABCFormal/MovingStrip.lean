import ABCFormal.MovingStripGeometry
import ABCFormal.MovingContourModel
import ABCFormal.MovingCutDef

/-! Exact contour decompositions for both physical preparations. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Set Filter Complex ProfileBox ProfileEndpoint ProfilePoleCap MovingContour
open scoped Topology

/-- Exactly one simple pole, the finite part of the threshold ray, and the
bottom horizontal line give the exact boxed-source evolution. -/
theorem boxed_exact_moving_cut (B : ProfileModel.Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) :
    ∀ᶠ q in atTop, ∀ t : ℝ, 0≤t → ∀ x : ℝ,
      B.boxedGreenEvolution q x t = exp (-I*(P q)^2*t) *
        (factor (P q) (B.spatialSlope q (P q)) (deriv (B.wall q) (P q)) *
          mode (P q) x * B.boxedSource q (P q)) + movingCut B.multiplier P q x t +
          horizontal (fun z => rootEnergy z*B.multiplier q x z) (2*Gamma P q) t := by
  filter_upwards [B.ground_strip_geometry hP] with q G
  intro t ht x
  simpa only [movingCut,neg_mul,sub_eq_add_neg] using
    B.boxed_shift G.momentum_pos G.energy_pos G.above_bottom G.below_axis G.thin ht G.root G.simple G.only x

/-- Corresponding exact full-space capped-ground source. Its Robin condition
and exponential tail are consequences of the actual capped-ground theorem. -/
theorem cap_exact_moving_cut (B : ProfileModel.Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {k : ℝ→ℝ} {vc : ℝ} (g : B.CappedGround vc k) :
    let e := fun q => (k q)^2
    let h := fun q => rootH vc q (k q)
    ∀ᶠ q in atTop, ∀ t : ℝ, 0≤t → ∀ x∈Ico 0 B.a,
      B.capGreenEvolution e h q x t = exp (-I*(P q)^2*t) *
        (factor (P q) (B.spatialSlope q (P q)) (deriv (B.wall q) (P q)) *
          mode (P q) x * B.capSource e h q (P q)) + movingCut (B.capMultiplier e h) P q x t +
          horizontal (fun z => rootEnergy z*B.capMultiplier e h q x z) (2*Gamma P q) t := by
  dsimp only
  filter_upwards [B.ground_strip_geometry hP,g.mode] with q G H
  intro t ht x hx
  simpa only [movingCut,neg_mul,sub_eq_add_neg] using B.cap_shift (q:=q) (e:=fun r => (k r)^2)
    (h:=fun r => rootH vc r (k r)) hx H.2.1 H.2.2.2.2.1
    G.momentum_pos G.energy_pos G.above_bottom G.below_axis G.thin ht G.root G.simple G.only

end ABCFormal.ProfileModel.Barrier
