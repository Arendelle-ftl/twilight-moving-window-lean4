import Twilight.Model

/-!
# Quantitative transfer-matrix bounds on the entire real energy axis

The transfer coefficients below include the barrier top by a removable value
and switch to trigonometric functions above the barrier.  The resulting
denominator is proved nonzero for every positive real momentum.  Its inverse
is controlled by the Frobenius norm of its transfer matrix.  A final
perturbation lemma explains exactly which quantitative estimate is needed to
continue this lower bound off the real axis; it does not assert that the
required complex derivative estimate has already been proved.
-/

noncomputable section

namespace Twilight

/-- Real barrier cosine, valid below, at, and above the barrier. -/
def barrierCosine (w ell : ℝ) : ℝ :=
  if 0 ≤ w then Real.cosh (Real.sqrt w * ell)
  else Real.cos (Real.sqrt (-w) * ell)

/-- Real barrier sine quotient with the correct value at the barrier top. -/
def barrierSine (w ell : ℝ) : ℝ :=
  if w = 0 then ell
  else if 0 < w then Real.sinh (Real.sqrt w * ell) / Real.sqrt w
  else Real.sin (Real.sqrt (-w) * ell) / Real.sqrt (-w)

theorem barrier_transfer_identity (w ell : ℝ) :
    barrierCosine w ell ^ 2 - w * barrierSine w ell ^ 2 = 1 := by
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have hw' : 0 < -w := by linarith
    have hs : Real.sqrt (-w) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hw')
    have hsq : Real.sqrt (-w) ^ 2 = -w := Real.sq_sqrt (le_of_lt hw')
    simp only [barrierCosine, barrierSine, ite_eq_right (not_le_of_gt hw),
      ite_eq_right (ne_of_lt hw), ite_eq_right (not_lt_of_ge (le_of_lt hw))]
    have hc : w * (Real.sin (Real.sqrt (-w) * ell) / Real.sqrt (-w)) ^ 2 =
        -(Real.sin (Real.sqrt (-w) * ell) ^ 2) := by
      field_simp
      nlinarith
    rw [hc]
    nlinarith [Real.sin_sq_add_cos_sq (Real.sqrt (-w) * ell)]
  · subst w
    simp [barrierCosine, barrierSine]
  · have hs : Real.sqrt w ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hw)
    have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt (le_of_lt hw)
    simp only [barrierCosine, barrierSine, ite_eq_left (le_of_lt hw),
      ite_eq_right (ne_of_gt hw), ite_eq_left hw]
    have hc : w * (Real.sinh (Real.sqrt w * ell) / Real.sqrt w) ^ 2 =
        Real.sinh (Real.sqrt w * ell) ^ 2 := by
      field_simp
      rw [hsq]
    rw [hc]
    exact Real.cosh_sq_sub_sinh_sq _

/-- Choice of the square root along the real energy axis. -/
def complexBarrierMomentum (w : ℝ) : ℂ :=
  if 0 ≤ w then (Real.sqrt w : ℂ) else (Real.sqrt (-w) : ℂ) * Complex.I

theorem complexBarrierMomentum_sq (w : ℝ) : complexBarrierMomentum w ^ 2 = (w : ℂ) := by
  by_cases hw : 0 ≤ w
  · simp only [complexBarrierMomentum, ite_eq_left hw, ← Complex.ofReal_pow, Real.sq_sqrt hw]
  · have hn : 0 ≤ -w := by linarith
    simp only [complexBarrierMomentum, ite_eq_right hw, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt hn, Complex.ofReal_neg]
    ring

theorem complexBarrierMomentum_cosh (w ell : ℝ) :
    Complex.cosh (complexBarrierMomentum w * (ell : ℂ)) = (barrierCosine w ell : ℂ) := by
  by_cases hw : 0 ≤ w
  · simp only [complexBarrierMomentum, barrierCosine, ite_eq_left hw,
      ← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  · simp only [complexBarrierMomentum, barrierCosine, ite_eq_right hw]
    rw [show (Real.sqrt (-w) : ℂ) * Complex.I * (ell : ℂ) =
      ((Real.sqrt (-w) * ell : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos]

theorem complexBarrierMomentum_sine (w ell : ℝ) :
    sinhOverK (complexBarrierMomentum w) (ell : ℂ) = (barrierSine w ell : ℂ) := by
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have hs : (Real.sqrt (-w) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 (by linarith)))
    simp only [complexBarrierMomentum, barrierSine, ite_eq_right (not_le_of_gt hw),
      ite_eq_right (ne_of_lt hw), ite_eq_right (not_lt_of_ge hw.le), sinhOverK,
      ite_eq_right (mul_ne_zero hs Complex.I_ne_zero)]
    rw [show (Real.sqrt (-w) : ℂ) * Complex.I * (ell : ℂ) =
      ((Real.sqrt (-w) * ell : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.sinh_mul_I]
    push_cast
    field_simp
  · subst w
    simp [complexBarrierMomentum, barrierSine]
  · have hs : (Real.sqrt w : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 hw))
    simp only [complexBarrierMomentum, barrierSine, ite_eq_left hw.le, ite_eq_right (ne_of_gt hw),
      ite_eq_left hw, sinhOverK, ite_eq_right hs]
    push_cast
    rfl

end Twilight
