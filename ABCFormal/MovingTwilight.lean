import ABCFormal.MovingExactWindow
import ABCFormal.MovingPositiveWindow
import ABCFormal.ProfileCommon

/-! Exact unitary evolution on the full moving twilight window. The only
inputs to the final theorem are a fixed barrier and a positive cap height
coefficient. The pole and the nodeless capped initial branch are constructed. -/
noncomputable section
namespace ABCFormal.MovingWindow
open Complex Filter Set MeasureTheory ProfileModel ProfileModel.Barrier ProfilePoleCap
open MovingGreen MovingProbabilityPrepared MovingProbabilityWindow
open scoped Topology

/-- The physical statements for a single preparation. The suprema use
unscaled physical time t, restricted by 8 S_q ≤ Γ_q t ≤ 12 S_q. -/
structure UnitaryTwilight (B : Barrier) (P : ℝ→ℂ) (ψ : ℝ→Twilight.HalfLineSpace)
    (J : ℝ→ℂ→ℂ) (A : ℝ→ℝ→ℂ→ℂ) : Prop where
  normalized : ∀ᶠ q in atTop, ‖ψ q‖=1
  positive : DenominatorsPositive B P J A
  wave : WaveBound B P (exactWave B ψ) J A
  probability : ProbabilityBound B P (exactWave B ψ) J A
  wave_sup_zero : Tendsto (windowSup (InWindow B P)
    (fun q t => errorNorm B.a (fun x => exactWave B ψ q x t) (fun x => mainTerm B P J A q x t))
    (fun q t => B.tailNorm J q*t^(-(3/2):ℝ))) atTop (𝓝 0)
  probability_sup_zero :
    let p := fun q t => wellProbability B.a (fun x => exactWave B ψ q x t)
    let m := fun q t => wellProbability B.a (fun x => mainTerm B P J A q x t)
    Tendsto (windowSup (InWindow B P) (fun q t => |p q t-m q t|) m) atTop (𝓝 0)
  late_crossing : ∀ᶠ q in atTop, ∀ X : ℝ, (3<X ∧
    B.poleNorm P J q * Real.exp (-X/2)=B.tailNorm J q*(Gamma P q/X)^(3/2:ℝ)) ↔
      X=B.twilight P J q
  coefficient : Tendsto (fun q => B.twilight P J q/B.action q) atTop (𝓝 10)
  resonance_coefficient : Tendsto (fun q => B.twilight P J q/B.resonanceAction P q) atTop (𝓝 10)
  crossing_in_window : ∀ᶠ q in atTop, InWindow B P q (B.twilight P J q/Gamma P q)

private theorem assemble {B : Barrier} {P : ℝ→ℂ} (hP : B.GroundPole P)
    {ψ : ℝ→Twilight.HalfLineSpace} {J : ℝ→ℂ→ℂ} {A : ℝ→ℝ→ℂ→ℂ}
    (hn : ∀ᶠ q in atTop, ‖ψ q‖=1) (hd : DenominatorsPositive B P J A)
    (h : WaveBound B P (exactWave B ψ) J A ∧ ProbabilityBound B P (exactWave B ψ) J A)
    (hover : Tendsto (fun q => ‖J q (P q)‖/‖J q 0‖) atTop (𝓝 (1/2:ℝ))) :
    UnitaryTwilight B P ψ J A := by
  have H := B.source_twilight hP J (by norm_num : (0:ℝ)<1/2) hover
  exact ⟨hn,hd,h.1,h.2,wave_sup B hP h.1,probability_sup B h.2,
    H.1,H.2.1,H.2.2,twilight_mem B hP H.2.1⟩

/-- The exact unitary window theorem for both normalized preparations.
No contour deformation, Green-to-unitary identity or asymptotic error
bound is assumed. Both preparations use the very same open Hamiltonian
and the very same ground resonance. -/
theorem exact_unitary_twilight (B : Barrier) (vc : ℝ) (hvc : 0<vc) :
    ∃ P : ℝ→ℂ, ∃ k : ℝ→ℝ, B.GroundPole P ∧ B.CappedGround vc k ∧
      UnitaryTwilight B P (fun _ => boxedVector B) B.boxedSource B.multiplier ∧
      UnitaryTwilight B P (cappedVector B vc k) (B.groundSource vc k)
        (B.capMultiplier (fun q => (k q)^2) (fun q => rootH vc q (k q))) := by
  obtain ⟨P,k,hP,g,hr,_,_,_⟩ := B.capped_twilight vc hvc
  exact ⟨P,k,hP,g,
    assemble hP (Eventually.of_forall fun _ => boxedVector_norm B)
      (boxed_denominators_pos B hP) (boxed_exact_window B hP) (ProfileBox.boxed_ratio B.well_pos hP.near),
    assemble hP (cappedVector_norm B g) (capped_denominators_pos B hP hvc g)
      (capped_exact_window B hP hvc g) hr⟩

end ABCFormal.MovingWindow
