import ABCFormal.MovingTwilight

/-! Fixed well and barrier widths, box barrier height q². This is a concrete
instantiation of the same exact-unitary theorem with an arbitrary positive cap
coefficient. In these units the action is q*d. -/
noncomputable section
namespace ABCFormal.SquareWindow
open Set ProfileModel ProfileTransfer ProfilePoleCap MovingGreen MovingWindow

def squareBarrier (a d : ℝ) (ha : 0<a) (hd : 0<d) : Barrier where
  a := a
  d := d
  U := fun _ => 1
  finite := .smooth continuous_const
  well_pos := ha
  width_pos := hd
  nonneg := fun _ _ => zero_le_one
  bounded := ⟨1,fun _ _ => le_rfl⟩
  full := fun s t _ hst _ => by simpa using sub_pos.mpr hst

theorem square_action {a d : ℝ} (ha : 0<a) (hd : 0<d) (q : ℝ) :
    (squareBarrier a d ha hd).action q=q*d := by
  simp [Barrier.action,Barrier.length,squareBarrier]

theorem square_exact_window {a d vc : ℝ} (ha : 0<a) (hd : 0<d) (hvc : 0<vc) :
    let B := squareBarrier a d ha hd
    ∃ P : ℝ→ℂ, ∃ k : ℝ→ℝ, B.GroundPole P ∧ B.CappedGround vc k ∧
      UnitaryTwilight B P (fun _ => boxedVector B) B.boxedSource B.multiplier ∧
      UnitaryTwilight B P (cappedVector B vc k) (B.groundSource vc k)
        (B.capMultiplier (fun q => (k q)^2) (fun q => rootH vc q (k q))) :=
  exact_unitary_twilight _ vc hvc

#print axioms square_exact_window
end ABCFormal.SquareWindow
