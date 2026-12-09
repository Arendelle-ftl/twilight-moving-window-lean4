import Twilight.Model
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Analyticity of the explicit matching functions

The apparent poles at `k = 0` and `K = 0` are removable analytically, not just
assigned the correct values. This file does not identify the matching function
with a Schrödinger resolvent or prove the spectral representation.
-/

noncomputable section

namespace Twilight

/-- The zero-extended sine quotient is the divided difference of sine. -/
theorem sineQuotient_eq_dslope : sineQuotient = dslope Complex.sin 0 := by
  funext k
  by_cases hk : k = 0
  · subst k
    simp [dslope_same, Complex.deriv_sin]
  · simp [sineQuotient, hk, dslope_of_ne, slope, div_eq_mul_inv, mul_comm]

/-- The hyperbolic quotient is the divided difference of the entire numerator. -/
theorem sinhOverK_eq_dslope (ell : ℂ) :
    (fun K => sinhOverK K ell) = dslope (fun K => Complex.sinh (K * ell)) 0 := by
  funext K
  by_cases hK : K = 0
  · subst K
    rw [sinhOverK_zero, dslope_same]
    have hd := ((hasDerivAt_id (0 : ℂ)).mul_const ell).csinh
    simpa only [id_eq, one_mul, zero_mul, Complex.cosh_zero] using hd.deriv.symm
  · simp [sinhOverK, hK, dslope_of_ne, slope, div_eq_mul_inv, mul_comm]

/-- The removable sine quotient is entire. -/
theorem differentiable_sineQuotient : Differentiable ℂ sineQuotient := by
  rw [sineQuotient_eq_dslope, ← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ nhds (0 : ℂ))).mpr
    Complex.differentiable_sin.differentiableOn

theorem analyticAt_sineQuotient (k : ℂ) : AnalyticAt ℂ sineQuotient k :=
  differentiable_sineQuotient.analyticAt k

/-- The removable hyperbolic quotient is entire in the barrier wave number. -/
theorem differentiable_sinhOverK (ell : ℂ) :
    Differentiable ℂ (fun K => sinhOverK K ell) := by
  rw [sinhOverK_eq_dslope, ← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ nhds (0 : ℂ))).mpr
    (Complex.differentiable_sinh.comp (differentiable_id.mul_const ell)).differentiableOn

theorem analyticAt_sinhOverK (K ell : ℂ) :
    AnalyticAt ℂ (fun K => sinhOverK K ell) K :=
  (differentiable_sinhOverK ell).analyticAt K

/-- The hyperbolic quotient is even, including at its removable point. -/
theorem sinhOverK_neg (K ell : ℂ) : sinhOverK (-K) ell = sinhOverK K ell := by
  by_cases hK : K = 0
  · simp [hK]
  · simp [sinhOverK, hK, neg_mul, Complex.sinh_neg]

/-- Principal square root used only on its analytic slit domain. -/
def barrierWaveNumber (q : ℝ) (k : ℂ) : ℂ :=
  ((q : ℂ) ^ 2 - k ^ 2) ^ (1 / 2 : ℂ)

/-- The branch satisfies the exact dispersion relation. -/
theorem barrierWaveNumber_sq (q : ℝ) (k : ℂ) :
    barrierWaveNumber q k ^ 2 = (q : ℂ) ^ 2 - k ^ 2 := by
  simpa only [barrierWaveNumber, one_div, Nat.cast_ofNat] using
    Complex.cpow_nat_inv_pow ((q : ℂ) ^ 2 - k ^ 2) (by norm_num : (2 : ℕ) ≠ 0)

end Twilight
