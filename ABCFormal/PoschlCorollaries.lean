import ABCFormal.Action
import ABCFormal.PoschlTeller

/-! Relate the full-line scattering probability to a half-line width only
when the multiplicative width/transmission comparison has separately been established.
Likewise the two observation windows have distinct preparation/observation hypotheses. -/
noncomputable section
namespace ABCFormal.PoschlTeller
open Real Filter MeasureTheory Set
open scoped Topology

/-- The auxiliary preparation potential is frozen at its crest to the right. -/
def cappedPotential (q B x : ℝ) : ℝ := potential q B (min x B)

end ABCFormal.PoschlTeller
