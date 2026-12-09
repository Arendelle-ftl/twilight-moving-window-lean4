import ABCFormal.MovingUnitaryResolvent
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Adjoint and positivity identities for the actual resolvent

These identities are proved from the actual Hamiltonian equations and its
proved symmetry. They do not construct a spectral measure or establish a
Stone formula.
-/

noncomputable section
namespace ABCFormal.MovingEvolution
open Twilight
open ABCFormal.ProfileModel (Barrier)

theorem nonreal_star_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : (star z).im ≠ 0 := by
  change -z.im ≠ 0
  exact neg_ne_zero.mpr hz

/-- The actual resolvents at conjugate parameters satisfy the adjoint pairing.
This uses their ranges in the actual Hamiltonian domain. -/
theorem halfLineResolvent_conjugate_pairing
    (barrier : DirichletFamily) (q : ℝ) (z : ℂ) (hz : z.im ≠ 0) (f g : HalfLineSpace) :
    @inner ℂ HalfLineSpace _
      (halfLineResolvent barrier q (star z) (nonreal_star_im_ne_zero hz) f) g =
    @inner ℂ HalfLineSpace _ f (halfLineResolvent barrier q z hz g) := by
  let u := halfLineResolventDomain barrier q (star z) (nonreal_star_im_ne_zero hz) f
  let v := halfLineResolventDomain barrier q z hz g
  have hu : closedHalfLineHamiltonian barrier q u = f + (star z) • (u : HalfLineSpace) :=
    sub_eq_iff_eq_add.mp (halfLineResolvent_equation barrier q (star z)
      (nonreal_star_im_ne_zero hz) f)
  have hv : closedHalfLineHamiltonian barrier q v = g + z • (v : HalfLineSpace) :=
    sub_eq_iff_eq_add.mp (halfLineResolvent_equation barrier q z hz g)
  have hs := closedHalfLineHamiltonian_symmetric barrier q u v
  rw [hu, hv, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right] at hs
  change @inner ℂ HalfLineSpace _ f v + star (star z) * @inner ℂ HalfLineSpace _ u v =
    @inner ℂ HalfLineSpace _ u g + z * @inner ℂ HalfLineSpace _ u v at hs
  rw [star_star] at hs
  exact (add_right_cancel hs).symm

/-- The adjoint of `(H-z)⁻¹` is `(H-conj z)⁻¹` for the actual Hamiltonian. -/
theorem halfLineResolvent_adjoint (barrier : DirichletFamily) (q : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    ContinuousLinearMap.adjoint (halfLineResolvent barrier q z hz) =
      halfLineResolvent barrier q (star z) (nonreal_star_im_ne_zero hz) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  exact halfLineResolvent_conjugate_pairing barrier q z hz

end ABCFormal.MovingEvolution
