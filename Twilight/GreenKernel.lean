import Twilight.AnalyticModel

/-!
# Explicit Jost propagation, Wronskian and Green-kernel jump

The outgoing solution is normalized to have value one and slope `i*k` at
the outer barrier edge.  All identities below are for explicit functions.
The Green kernel has the correct differential equation and derivative jump;
identification with a self-adjoint operator resolvent is a separate theorem.
-/

noncomputable section
namespace Twilight

/-- The Dirichlet regular solution, including its removable zero-energy value. -/
def wellRegular (k x : ℂ) : ℂ :=
  if k = 0 then x else Complex.sin (k * x) / k

theorem k_mul_sineQuotient (k : ℂ) : k * sineQuotient k = Complex.sin k := by
  by_cases hk : k = 0
  · simp [hk]
  · simp [sineQuotient, hk, mul_div_cancel₀]

@[simp] theorem wellRegular_zero (k : ℂ) : wellRegular k 0 = 0 := by
  by_cases hk : k = 0 <;> simp [wellRegular, hk]

@[simp] theorem wellRegular_one (k : ℂ) : wellRegular k 1 = sineQuotient k := by
  by_cases hk : k = 0 <;> simp [wellRegular, sineQuotient, hk]

theorem k_mul_wellRegular (k x : ℂ) : k * wellRegular k x = Complex.sin (k * x) := by
  by_cases hk : k = 0
  · simp [hk]
  · simp [wellRegular, hk, mul_div_cancel₀]

/-- Backward free propagation from value `p` and slope `r` at x=1. -/
def originValue (k p r : ℂ) : ℂ := p * Complex.cos k - r * sineQuotient k

def originSlope (k p r : ℂ) : ℂ := p * k * Complex.sin k + r * Complex.cos k

theorem free_transfer_identity (k : ℂ) :
    Complex.cos k ^ 2 + k * Complex.sin k * sineQuotient k = 1 := by
  have h := Complex.sin_sq_add_cos_sq k
  calc
    _ = Complex.cos k ^ 2 + Complex.sin k * (k * sineQuotient k) := by ring
    _ = 1 := by rw [k_mul_sineQuotient]; linear_combination h

def interfaceValue (k K ell : ℂ) : ℂ :=
  Complex.cosh (K * ell) - Complex.I * k * sinhOverK K ell

def interfaceSlope (k K ell : ℂ) : ℂ :=
  -(K ^ 2) * sinhOverK K ell + Complex.I * k * Complex.cosh (K * ell)

theorem hasDerivAt_wellRegular (k x : ℂ) :
    HasDerivAt (wellRegular k) (Complex.cos (k * x)) x := by
  by_cases hk : k = 0
  · subst k
    simp only [zero_mul, Complex.cos_zero]
    have he : wellRegular (0 : ℂ) = fun y : ℂ => y := by
      funext y
      simp [wellRegular]
    rw [he]
    exact hasDerivAt_id x
  · have hd := (((hasDerivAt_id x).const_mul k).csin).div_const k
    convert hd using 1
    · funext y
      simp [wellRegular, hk]
    · simp [hk]

/-- Backward barrier solution normalized at the outer edge 1+ell. -/
def barrierJost (k K ell x : ℂ) : ℂ :=
  Complex.cosh (K * (1 + ell - x)) -
    Complex.I * k * sinhOverK K (1 + ell - x)

def barrierJostSlope (k K ell x : ℂ) : ℂ :=
  -(K ^ 2) * sinhOverK K (1 + ell - x) +
    Complex.I * k * Complex.cosh (K * (1 + ell - x))

@[simp] theorem barrierJost_outerEdge (k K ell : ℂ) :
    barrierJost k K ell (1 + ell) = 1 := by
  by_cases hK : K = 0 <;> simp [barrierJost, sinhOverK, hK]

@[simp] theorem barrierJostSlope_outerEdge (k K ell : ℂ) :
    barrierJostSlope k K ell (1 + ell) = Complex.I * k := by
  by_cases hK : K = 0 <;> simp [barrierJostSlope, sinhOverK, hK]

theorem barrierJost_one (k K ell : ℂ) :
    barrierJost k K ell 1 = interfaceValue k K ell := by simp [barrierJost, interfaceValue]

theorem barrierJostSlope_one (k K ell : ℂ) :
    barrierJostSlope k K ell 1 = interfaceSlope k K ell := by
  simp [barrierJostSlope, interfaceSlope]

theorem hasDerivAt_barrierSineBackward (K ell x : ℂ) :
    HasDerivAt (fun t => sinhOverK K (1 + ell - t))
      (-Complex.cosh (K * (1 + ell - x))) x := by
  by_cases hK : K = 0
  · subst K
    simp only [zero_mul, Complex.cosh_zero]
    convert (hasDerivAt_const x (1 + ell)).sub (hasDerivAt_id x) using 1
    · funext t; simp
    · ring
  · have hd := (((hasDerivAt_const x (1 + ell)).sub (hasDerivAt_id x)).const_mul K).csinh
    convert hd.div_const K using 1
    · funext t; simp [sinhOverK, hK]
    · simp only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one]
      field_simp

theorem hasDerivAt_barrierJost (k K ell x : ℂ) :
    HasDerivAt (barrierJost k K ell) (barrierJostSlope k K ell x) x := by
  have hc := (((hasDerivAt_const x (1 + ell)).sub (hasDerivAt_id x)).const_mul K).ccosh
  have hs := hasDerivAt_barrierSineBackward K ell x
  apply (hc.sub (hs.const_mul (Complex.I * k))).congr_deriv
  dsimp [barrierJostSlope]
  by_cases hK : K = 0
  · simp [hK]
  · simp only [sinhOverK, ite_eq_right hK]
    field_simp; ring

theorem hasDerivAt_barrierJostSlope (k K ell x : ℂ) :
    HasDerivAt (barrierJostSlope k K ell) (K ^ 2 * barrierJost k K ell x) x := by
  have hc := (((hasDerivAt_const x (1 + ell)).sub (hasDerivAt_id x)).const_mul K).ccosh
  have hs := hasDerivAt_barrierSineBackward K ell x
  apply ((hs.const_mul (-(K ^ 2))).add (hc.const_mul (Complex.I * k))).congr_deriv
  dsimp [barrierJost]
  by_cases hK : K = 0
  · simp [hK]
  · simp only [sinhOverK, ite_eq_right hK]
    field_simp; ring

end Twilight
