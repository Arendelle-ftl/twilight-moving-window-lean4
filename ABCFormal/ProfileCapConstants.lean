import ABCFormal.ProfileBox
import ABCFormal.Square

/-! The threshold and first-energy divided differences of the regular well
mode, including their ratio. -/
noncomputable section
namespace ABCFormal.ProfileCap
open Complex ABCFormal.Square Twilight

theorem well_momentum (a : ℝ) (p : ℂ) :
    p*well 0 a (p^2)=Complex.sin (p*(a:ℂ)) := by
  by_cases h : p=0
  · simp [h]
  have hs : (p*I)^2 = -(p^2) := by rw [mul_pow,I_sq]; ring
  simp only [well, Complex.ofReal_zero, zero_pow (by decide : (2:ℕ)≠0),zero_sub]
  rw [energyBarrierSine_eq _ hs]
  simp only [sinhOverK,ite_eq_right (mul_ne_zero h I_ne_zero)]
  rw [show p*I*(a:ℂ)=p*(a:ℂ)*I by ring,Complex.sinh_mul_I]
  field_simp [h,I_ne_zero]

private theorem differentiate_momentum_identity {F : ℂ → ℂ} (a p : ℂ) (hp : p ≠ 0)
    (hF : DifferentiableAt ℂ F (p ^ 2)) (hzero : F (p ^ 2) = 0)
    (hc : Complex.cos (p * a) = -1) (heq : ∀ t : ℂ, t * F (t ^ 2) = Complex.sin (t * a)) :
    deriv F (p ^ 2) = -a / (2 * p ^ 2) := by
  have d := (hasDerivAt_id p).fun_mul (hF.hasDerivAt.comp p ((hasDerivAt_id p).fun_pow 2))
  change HasDerivAt (fun t : ℂ => t * F (t ^ 2)) _ p at d
  have eq : (fun t : ℂ => t * F (t ^ 2)) = (fun t => Complex.sin (t * a)) := funext heq
  rw [eq] at d
  have e := (((hasDerivAt_id p).mul_const a).csin).unique d
  simp only [Function.comp_apply, id_eq, hc, one_mul, hzero, zero_add, Nat.cast_ofNat] at e
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hp))).mpr
  linear_combination -e

theorem free_ground_derivative {a : ℝ} (ha : 0<a) :
    let p : ℂ := ((Real.pi/a:ℝ):ℂ)
    well 0 a (p^2)=0 ∧ deriv (well 0 a) (p^2) = -(a:ℂ)/(2*p^2) := by
  let p : ℂ := ((Real.pi/a:ℝ):ℂ)
  change well 0 a (p^2)=0 ∧ _
  have hp : p≠0 := ofReal_ne_zero.mpr (div_pos Real.pi_pos ha).ne'
  have hphase : p*(a:ℂ)=(Real.pi:ℂ) := by dsimp [p]; exact_mod_cast div_mul_cancel₀ Real.pi ha.ne'
  have hs := well_momentum a p
  rw [hphase,Complex.sin_pi] at hs
  have hzero := (mul_eq_zero.mp hs).resolve_left hp
  refine ⟨hzero, differentiate_momentum_identity (a:ℂ) p hp
    (well_analytic 0 a _).differentiableAt hzero ?_ (well_momentum a)⟩
  rw [hphase, Complex.cos_pi]

theorem free_overlap_ratio {a : ℝ} (ha : 0<a) :
    let E : ℂ := ((Real.pi/a:ℝ):ℂ)^2
    ((well 0 a 0/(0-E))/deriv (well 0 a) E)=2 := by
  let p : ℂ := ((Real.pi/a:ℝ):ℂ)
  have hp : p≠0 := ofReal_ne_zero.mpr (div_pos Real.pi_pos ha).ne'
  change ((well 0 a 0/(0-p^2))/deriv (well 0 a) (p^2))=2
  have hd := (free_ground_derivative ha).2
  change deriv (well 0 a) (p^2) = -(a:ℂ)/(2*p^2) at hd
  rw [hd]
  simp only [well, Complex.ofReal_zero, zero_pow (by decide : (2:ℕ)≠0),sub_zero,
    energyBarrierSine_zero,zero_sub]
  field_simp [hp,ofReal_ne_zero.mpr ha.ne']

end ABCFormal.ProfileCap
