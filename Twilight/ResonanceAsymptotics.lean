import Twilight.FixedModeRoots

noncomputable section
open Filter
open scoped Topology
namespace Twilight

theorem analyticAt_scaledBarrierRoot_momentum {s k : ℂ}
    (hs : 1 - (s * k) ^ 2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (scaledBarrierRoot s) k :=
  (analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).pow 2)).cpow analyticAt_const hs

end Twilight
