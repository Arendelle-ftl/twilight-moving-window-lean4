import ABCFormal.MovingGreenMatched
import ABCFormal.ProfileWallExterior

noncomputable section
namespace ABCFormal.MovingGreen
open Complex Set Filter MeasureTheory ProfileTransfer ProfileBasis ProfileCapGreen
open scoped Topology Interval

def capInput (B : ProfileModel.Barrier) (e h : ℝ→ℝ) (q x : ℝ) : ℂ :=
  (B.regular q).y (e q) x / (Real.sqrt (B.capMass e h q):ℂ)

theorem capInput_cont (B : ProfileModel.Barrier) (e h : ℝ→ℝ) (q : ℝ) :
    Continuous (capInput B e h q) := ((B.regular q).cy _).div_const _

theorem prepared_cap_eq (B : ProfileModel.Barrier) (e h : ℝ→ℝ) (q x : ℝ) :
    prepared B (capInput B e h q) (h q) x =
      ProfileWall.capState (B.regular q) (B.a+B.d) (h q) (e q) x /
        (Real.sqrt (B.capMass e h q):ℂ) := by
  rcases lt_trichotomy x (B.a+B.d) with hx|rfl|hx
  · simp [prepared,ProfileTransfer.join,capInput,ProfileWall.capState,not_le_of_gt hx,hx.le]
  · simp [prepared,ProfileTransfer.join,capInput,ProfileWall.capState,decay]
  · simp [prepared,ProfileTransfer.join,capInput,ProfileWall.capState,decay,hx.le,not_le_of_gt hx]
    ring

theorem ordered_cap (B : ProfileModel.Barrier) (e h : ℝ→ℝ) (q x : ℝ) (p : ℂ)
    (hh : 0<h q + p.im) :
    ordered B q p (capInput B e h q) (h q) x = B.capGreen e h q x p := by
  let b := B.a+B.d
  let s := B.regular q
  let o := outgoing (B.greenBasis q) s b p
  let n : ℂ := Real.sqrt (B.capMass e h q)
  have h₁ : left (s.y (p^2)) (capInput B e h q) x =
      (∫ y in (0:ℝ)..x, s.y (p^2) y*s.y (e q) y) / n := by
    simp only [left,capInput,←mul_div_assoc,intervalIntegral.integral_div,n,s]
  have h₂ : (∫ y in x..b, o.y y*capInput B e h q y)=
      (∫ y in x..b, o.y y*s.y (e q) y)/n := by
    simp only [capInput,←mul_div_assoc,intervalIntegral.integral_div,n,s]
  have h₃ := (ProfileCap.damped_plane (s.y (e q) b) p hh).2
  change (o.y x*left (s.y (p^2)) (capInput B e h q) x+s.y (p^2) x*
    ((∫ y in x..b, o.y y*capInput B e h q y)+capInput B e h q b/((h q:ℂ)-I*p))) / _ =
    (o.y x*(∫ y in (0:ℝ)..x, s.y (p^2) y*s.y (e q) y)+
    s.y (p^2) x*(∫ y in x..b, o.y y*s.y (e q) y)+
    s.y (p^2) x*(∫ y in Ioi (0:ℝ), s.y (e q) b*Complex.exp (I*p*y)*(Real.exp (-(h q*y)):ℂ))) / _ / n
  rw [h₁,h₂,h₃]
  change (_+_ * (_ / n + (s.y (e q) b / n) / _)) / _ = _
  ring

end ABCFormal.MovingGreen
