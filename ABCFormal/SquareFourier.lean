import ABCFormal.FourierEndpoint
import ABCFormal.Square
import Twilight.Shapes

/-! Real-energy localized Fourier asymptotics for the matched square potentials
of A and B, with energy measured from the exterior floor.
The boxed ground input is the real function sin(π y) on the unit well. -/

noncomputable section
namespace ABCFormal.Square
open Filter Set MeasureTheory Complex Twilight
open scoped Topology Interval

/-- The well-to-ground overlap is the integral of the regular solution against
the initial sine wave, in shifted energy coordinates. -/
def modeOverlap (s : ℝ) (w : ℂ) : ℂ :=
  ∫ y : ℝ in (0:ℝ)..1, well s y w * (Real.sin (Real.pi*y):ℂ)

/-- Evaluate the actual integral. The excluded denominator is strictly
positive at the exterior threshold, even in the unshifted well. -/
theorem modeOverlap_eq {s : ℝ} {w : ℂ}
    (hden : (Real.pi:ℂ)^2+((s:ℂ)^2-w) ≠ 0) :
    modeOverlap s w = (Real.pi:ℂ)*well s 1 w / ((Real.pi:ℂ)^2+((s:ℂ)^2-w)) := by
  let k := Twilight.energySqrt ((s:ℂ)^2-w)
  have hk2 : k^2 = (s:ℂ)^2-w := Twilight.energySqrt_sq _
  have hw (y : ℝ) : well s y w = sinhOverK k y := energyBarrierSine_eq _ hk2
  have hn : (Real.pi:ℂ)^2+k^2 ≠ 0 := by rwa [hk2]
  unfold modeOverlap
  simp_rw [hw]
  rw [← hk2]
  by_cases hk : k=0
  · simp only [hk, sinhOverK_zero, Complex.ofReal_one, mul_one, zero_pow (by decide : 2 ≠ 0),
      add_zero]
    rw [show (fun y : ℝ => (y:ℂ)*(Real.sin (Real.pi*y):ℂ)) =
      fun y : ℝ => ((y*Real.sin (Real.pi*y):ℝ):ℂ) by ext y; norm_cast]
    rw [intervalIntegral.integral_ofReal, Twilight.integral_x_sin_pi]
    push_cast
    field_simp [Real.pi_ne_zero]
  let P := fun z : ℂ =>
    (Complex.cosh (k*z)*Complex.sin ((Real.pi:ℂ)*z) -
      ((Real.pi:ℂ)/k)*Complex.sinh (k*z)*Complex.cos ((Real.pi:ℂ)*z)) /
        ((Real.pi:ℂ)^2+k^2)
  have hp (z : ℂ) : HasDerivAt P
      (Complex.sinh (k*z)/k * Complex.sin ((Real.pi:ℂ)*z)) z := by
    have h₁ := (hasDerivAt_id z).const_mul k
    have h₂ := (hasDerivAt_id z).const_mul (Real.pi:ℂ)
    apply (((h₁.ccosh.mul h₂.csin).sub
      ((h₁.csinh.const_mul ((Real.pi:ℂ)/k)).mul h₂.ccos)).div_const ((Real.pi:ℂ)^2+k^2)).congr_deriv
    simp only [id_eq, mul_one]
    field_simp [hk, hn]
    ring
  have hint : IntervalIntegrable (fun y : ℝ =>
    Complex.sinh (k*y)/k * Complex.sin ((Real.pi:ℂ)*y)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (f:=fun y : ℝ => P (y : ℂ))
    (f':=fun y : ℝ => Complex.sinh (k*y)/k * Complex.sin ((Real.pi:ℂ)*y))
    (fun y _ => (hp (y:ℂ)).comp_ofReal) hint
  simp only [sinhOverK, ite_eq_right hk, Complex.ofReal_one, mul_one, Complex.ofReal_sin,
    Complex.ofReal_mul]
  rw [hi]
  simp [P]
  ring

private theorem overlap_den_ne (s : ℝ) : (Real.pi:ℂ)^2+((s:ℂ)^2-0) ≠ 0 := by
  simp only [sub_zero]
  exact_mod_cast (by positivity : Real.pi^2+s^2 ≠ 0)

theorem modeOverlap_zero_ne {s : ℝ} (hs : 0 ≤ s) : modeOverlap s 0 ≠ 0 := by
  rw [modeOverlap_eq (overlap_den_ne s),well_zero]
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (Complex.ofReal_ne_zero.mpr (h_pos hs (by norm_num : 0 < (1:ℝ))).ne')) (overlap_den_ne s)

/-- Ground-to-ground multiplier. For the normalized boxed sine wave, multiply
by two. This factor is the product of the two square-root normalizations. -/
def survivalFactor (s β d : ℝ) (w : ℂ) : ℂ :=
  modeOverlap s w ^ 2 / ((Real.pi:ℂ)*delta s β d w)

end ABCFormal.Square
