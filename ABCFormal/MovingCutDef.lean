import ABCFormal.ProfileIdentification
import ABCFormal.FourierEndpoint

/-! The finite descending threshold ray at twice the ground-state width. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Complex

def movingCut (A : ℝ→ℝ→ℂ→ℂ) (P : ℝ→ℂ) (q x t : ℝ) :=
  -I*finiteThreshold (fun s => rootEnergy (-I)*A q x (((-s:ℝ):ℂ)*I)) (2*Gamma P q) t

end ABCFormal.ProfileModel.Barrier
