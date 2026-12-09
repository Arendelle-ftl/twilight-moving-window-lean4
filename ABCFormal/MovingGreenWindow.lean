import ABCFormal.MovingStrip
import ABCFormal.MovingWindowEstimate
import ABCFormal.MovingBottomResult
import ABCFormal.MovingVertical

/-! Uniform relative remainder in the exact Green evolution for the boxed and
complete capped ground preparations, observed in the well. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Set Filter Complex ProfileBox ProfilePoleCap MovingWindow
open scoped Topology

/-- Boxed first sine preparation. The single eventual height works for every
time in the entire window. The error is measured relative to the tail envelope. -/
theorem boxed_green_moving_window (B : ProfileModel.Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ t : ℝ, InWindow B P q t →
      errorNorm B.a (fun x => B.boxedGreenEvolution q x t)
        (fun x => mainTerm B P B.boxedSource B.multiplier q x t) ≤
        ε*(B.tailNorm B.boxedSource q*t^(-(3/2):ℝ)) := by
  have hJ : 0<‖overlap B.a 0‖ :=
    (overlap_zero_pos B.well_pos).trans_le (Complex.re_le_norm _)
  apply from_contour B hP (j:=‖overlap B.a 0‖) _ _ (B.moving_vertical_box hP) hJ tendsto_const_nhds
  · filter_upwards [B.boxed_exact_moving_cut hP,window_pos_eventually B hP] with q he ht
    exact fun x _ t h => he t (ht t h).le x
  · filter_upwards [B.bottom_box hP] with q h
    exact fun x hx => h x ⟨hx.1.le,hx.2.le⟩

/-- The prepared vector is the normalized ground state on the complete capped
half-line, including its exterior exponential. -/
theorem capped_green_moving_window (B : ProfileModel.Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {vc : ℝ} (hvc : 0<vc) {k : ℝ→ℝ} (g : B.CappedGround vc k) :
    let e := fun q => (k q)^2
    let h := fun q => rootH vc q (k q)
    let J := B.capSource e h
    let A := B.capMultiplier e h
    ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ t : ℝ, InWindow B P q t →
      errorNorm B.a (fun x => B.capGreenEvolution e h q x t)
        (fun x => mainTerm B P J A q x t) ≤ ε*(B.tailNorm J q*t^(-(3/2):ℝ)) := by
  dsimp only
  have hS := scale_pos B.well_pos
  apply from_contour B hP (j:=2/scale B.a) _ _ (B.moving_vertical_cap hP hvc g)
    (div_pos (by norm_num) hS) (B.capped_prefactors hvc hP g).1
  · filter_upwards [B.cap_exact_moving_cut hP g,window_pos_eventually B hP] with q he ht
    exact fun x hx t h => he t (ht t h).le x ⟨hx.1.le,hx.2⟩
  · filter_upwards [B.bottom_cap hP hvc g] with q h
    exact fun x hx => h x ⟨hx.1.le,hx.2.le⟩

end ABCFormal.ProfileModel.Barrier
