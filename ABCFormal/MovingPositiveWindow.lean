import ABCFormal.MovingPreparedSup
import ABCFormal.ProfileCapStrength

/-! Strict positivity of the physical denominators in both uniform
relative errors, for every time in the moving window. -/
noncomputable section
namespace ABCFormal.MovingProbabilityPrepared
open Complex Filter Set MeasureTheory ProfileBox ProfilePoleCap ProfileModel ProfileModel.Barrier
  MovingWindow MovingProbability MovingProbabilityWindow
open scoped Topology Interval

def DenominatorsPositive (B : Barrier) (P : ℝ→ℂ) (J : ℝ→ℂ→ℂ) (A : ℝ→ℝ→ℂ→ℂ) :=
  ∀ᶠ q in atTop, ∀ t, InWindow B P q t →
    0<B.tailNorm J q*t^(-(3/2):ℝ) ∧
    0<wellProbability B.a (fun x => mainTerm B P J A q x t)

theorem main_probability_positive (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {J : ℝ→ℂ→ℂ} {A : ℝ→ℝ→ℂ→ℂ} {j : ℝ} (hj : 0<j)
    (hJ : Tendsto (fun q => ‖J q 0‖) atTop (𝓝 j))
    (hV : ∀ q, (∀ x : ℝ, fourierLead (A q x 0)=tailScalar A q*(x:ℂ)) ∧
      B.tailNorm J q=‖tailScalar A q‖*size B.a 0) :
    DenominatorsPositive B P J A := by
  obtain ⟨b,hb,H⟩ := tail_lower B hj hJ
  obtain ⟨C,hC,hCo⟩ := coercive B.well_pos
  filter_upwards [H,window_pos_eventually B hP,hP.near.eventually hCo] with q hlow hpos hco
  intro t hwin
  have htail : 0<B.tailNorm J q := pos_of_mul_pos_right (hb.trans_le hlow) (sq_nonneg _)
  have hpow : 0<t^(-(3/2):ℝ) := Real.rpow_pos_of_pos (hpos t hwin) _
  have hn : 0<‖tailScalar A q‖ := pos_of_mul_pos_left ((hV q).2 ▸ htail) (size_zero_pos B.well_pos).le
  let d : ℂ := (t^(-(3/2):ℝ):ℝ) • tailScalar A q
  let c := Complex.exp (-I*(P q)^2*t)*factor (P q) (B.spatialSlope q (P q))
    (deriv (B.wall q) (P q))*J q (P q)
  have hd : 0<‖d‖ := by simpa [d,norm_smul,Real.norm_eq_abs,abs_of_pos hpow] using mul_pos hpow hn
  have main (x : ℝ) : mainTerm B P J A q x t=c*mode (P q) x+d*(x:ℂ) := by
    unfold mainTerm poleTerm
    rw [(hV q).1 x]
    simp only [c,d,Complex.real_smul]; ring
  refine ⟨mul_pos htail hpow,?_⟩
  simp only [wellProbability,main]
  exact (mul_pos hC (sq_pos_of_pos (hd.trans_le (le_max_right ‖c‖ ‖d‖)))).trans_le (hco c d)

theorem boxed_denominators_pos (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) :
    DenominatorsPositive B P B.boxedSource B.multiplier :=
  main_probability_positive B hP (j:=‖overlap B.a 0‖)
    ((overlap_zero_pos B.well_pos).trans_le (Complex.re_le_norm _)) tendsto_const_nhds B.boxed_tail_vector

theorem capped_denominators_pos (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {vc : ℝ} (hvc : 0<vc) {k : ℝ→ℝ} (g : B.CappedGround vc k) :
    let e := fun q => (k q)^2
    let h := fun q => rootH vc q (k q)
    DenominatorsPositive B P (B.capSource e h) (B.capMultiplier e h) :=
  main_probability_positive B hP (j:=2/scale B.a) (div_pos (by norm_num) (scale_pos B.well_pos))
    (B.capped_prefactors hvc hP g).1 (B.capped_tail_vector _ _)

end ABCFormal.MovingProbabilityPrepared
