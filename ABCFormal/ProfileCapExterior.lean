import ABCFormal.CapSpectrumProjection

/-! Integration over the entire exponential tail, with arbitrary exit data
at the right edge of a finite barrier. -/
noncomputable section
namespace ABCFormal.ProfileCap
open Set Filter Complex MeasureTheory
open scoped Topology Interval

theorem damped_plane (N p : ℂ) {h : ℝ} (hp : 0 < h+p.im) :
    let f := fun x : ℝ => N*Complex.exp (I*p*x) * (Real.exp (-(h*x)):ℂ)
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), f x) = N/((h:ℂ)-I*p) := by
  let Z := I*p-(h:ℂ)
  have hz : Z.re<0 := by
    simp only [Z, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_sub]
    linarith
  have eq (x : ℝ) : N*Complex.exp (I*p*x) * (Real.exp (-(h*x)):ℂ) = N*Complex.exp (Z*x) := by
    rw [Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul]
    dsimp [Z]
    rw [sub_mul,sub_eq_add_neg,Complex.exp_add,mul_assoc]
  constructor
  · simp_rw [eq]
    exact (integrableOn_exp_mul_complex_Ioi hz 0).const_mul _
  · simp_rw [eq]
    rw [integral_const_mul,integral_exp_mul_complex_Ioi hz 0]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    dsimp [Z]
    rw [show I*p-h= -((h:ℂ)-I*p) by ring, neg_div_neg_eq]
    ring

end ABCFormal.ProfileCap
