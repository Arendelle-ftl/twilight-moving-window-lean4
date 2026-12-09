import ABCFormal.MovingProbabilityWindow
import ABCFormal.MovingWindowEstimate
import ABCFormal.MovingTailVector

/-! Relative probability error for the actual main terms of both preparations. -/
noncomputable section
namespace ABCFormal.MovingProbabilityPrepared
open Complex Filter Set MeasureTheory ProfileBox ProfileModel ProfileModel.Barrier MovingWindow
open MovingProbabilityWindow
open scoped Topology Interval

def Measured (B : Barrier) (P : ℝ→ℂ) (U : ℝ→ℝ→ℝ→ℂ) :=
  ∀ᶠ q in atTop, ∀ t, InWindow B P q t →
    MemLp (fun x => U q x t) 2 (volume.restrict (Ioc 0 B.a))

def WaveBound (B : Barrier) (P : ℝ→ℂ) (U : ℝ→ℝ→ℝ→ℂ)
    (J : ℝ→ℂ→ℂ) (A : ℝ→ℝ→ℂ→ℂ) :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ t, InWindow B P q t →
    errorNorm B.a (fun x => U q x t) (fun x => mainTerm B P J A q x t) ≤
      ε*(B.tailNorm J q*t^(-(3/2):ℝ))

def ProbabilityBound (B : Barrier) (P : ℝ→ℂ) (U : ℝ→ℝ→ℝ→ℂ)
    (J : ℝ→ℂ→ℂ) (A : ℝ→ℝ→ℂ→ℂ) :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ t, InWindow B P q t →
    |wellProbability B.a (fun x => U q x t) -
      wellProbability B.a (fun x => mainTerm B P J A q x t)| ≤
      ε*wellProbability B.a (fun x => mainTerm B P J A q x t)

private theorem physical (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {U : ℝ→ℝ→ℝ→ℂ} {J : ℝ→ℂ→ℂ} {A : ℝ→ℝ→ℂ→ℂ}
    (hV : ∀ q, (∀ x : ℝ, fourierLead (A q x 0)=tailScalar A q*(x:ℂ)) ∧
      B.tailNorm J q=‖tailScalar A q‖*size B.a 0)
    (hU : Measured B P U) (hw : WaveBound B P U J A) : ProbabilityBound B P U J A := by
  let D := tailScalar A
  let d := fun (q t : ℝ) => (t^(-(3/2):ℝ):ℝ) • D q
  let c := fun (q t : ℝ) => Complex.exp (-I*(P q)^2*t) *
    factor (P q) (B.spatialSlope q (P q)) (deriv (B.wall q) (P q))*J q (P q)
  have hlead (q x : ℝ) : fourierLead (A q x 0)=D q*(x:ℂ) := (hV q).1 x
  have main (q x t : ℝ) : mainTerm B P J A q x t=c q t*mode (P q) x+d q t*(x:ℂ) := by
    unfold mainTerm poleTerm
    rw [hlead q x]
    simp only [c,d,Complex.real_smul]; ring
  have ds (q t : ℝ) (ht : 0<t) : size B.a 0 * ‖d q t‖= B.tailNorm J q*t^(-(3/2):ℝ) := by
    simp only [d,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ht _)]
    rw [(hV q).2]; dsimp [D]; ring
  have h := relative B.well_pos (size_zero_pos B.well_pos) P hP.near (InWindow B P)
    (fun q t x => U q x t) c d hU (by
      intro η hη
      filter_upwards [hw η hη,window_pos_eventually B hP] with q hh ht t hwt
      simpa only [wellProbability,←main,ds q t (ht t hwt),errorNorm] using hh t hwt)
  intro ε hε
  filter_upwards [h ε hε] with q hh t ht
  simpa only [MovingProbability.profileMass,wellProbability,←main] using hh t ht

theorem boxed (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) {U : ℝ→ℝ→ℝ→ℂ}
    (hU : Measured B P U) (hw : WaveBound B P U B.boxedSource B.multiplier) :
    ProbabilityBound B P U B.boxedSource B.multiplier :=
  physical B hP B.boxed_tail_vector hU hw

theorem cap (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) {U : ℝ→ℝ→ℝ→ℂ}
    (e h : ℝ→ℝ) (hU : Measured B P U)
    (hw : WaveBound B P U (B.capSource e h) (B.capMultiplier e h)) :
    ProbabilityBound B P U (B.capSource e h) (B.capMultiplier e h) :=
  physical B hP (B.capped_tail_vector e h) hU hw

end ABCFormal.MovingProbabilityPrepared
