import ABCFormal.PoschlSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Positive Euler-product bounds on the exact threshold Gauss series. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace ABCFormal.PoschlSeries

/-- Truncated Euler product for sinh(πq)/(πq). -/
def eulerProduct (q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 + q^2 / ((j:ℝ)+1)^2)

theorem eulerProduct_succ (q : ℝ) (n : ℕ) : eulerProduct q (n+1) =
    eulerProduct q n * (1 + q^2 / ((n:ℝ)+1)^2) := by simp [eulerProduct, Finset.prod_range_succ]

theorem eulerProduct_nonneg (q : ℝ) (n : ℕ) : 0 ≤ eulerProduct q n := by
  unfold eulerProduct
  exact Finset.prod_nonneg fun i _ => by positivity

theorem eulerProduct_mono (q : ℝ) : Monotone (eulerProduct q) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [eulerProduct_succ]
  exact le_mul_of_one_le_right (eulerProduct_nonneg _ _) (le_add_of_nonneg_right (by positivity))

theorem scaledCoeff_succ (q : ℝ) (n : ℕ) :
    ((n:ℝ)+2)*realCoeff (q^2) (n+2) =
      (((n:ℝ)+1)*realCoeff (q^2) (n+1)) *
        (1+q^2 / (((n:ℝ)+1)*((n:ℝ)+2))) := by
  rw [show n+2=(n+1)+1 by omega, realCoeff]
  unfold numerator
  push_cast
  field_simp
  ring

theorem scaledCoeff_bounds (q : ℝ) (n : ℕ) :
    q^2/(1+q^2)*eulerProduct q (n+1) ≤ ((n:ℝ)+1)*realCoeff (q^2) (n+1) ∧
    ((n:ℝ)+1)*realCoeff (q^2) (n+1) ≤ q^2*eulerProduct q n := by
  induction n with
  | zero =>
    simp [eulerProduct, realCoeff, numerator]
    field_simp; exact le_rfl
  | succ n ih =>
    have h1 : (0:ℝ)<(n:ℝ)+1 := by positivity
    have h2 : (0:ℝ)<(n:ℝ)+2 := by positivity
    have ha : ((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)*((n:ℝ)+2) := by nlinarith
    have hb : ((n:ℝ)+1)*((n:ℝ)+2) ≤ ((n:ℝ)+2)^2 := by nlinarith
    have ha' := div_le_div_of_nonneg_left (sq_nonneg q) (sq_pos_of_pos h1) ha
    have hb' := div_le_div_of_nonneg_left (sq_nonneg q) (mul_pos h1 h2) hb
    rw [show (n.succ:ℝ)+1=(n:ℝ)+2 by push_cast; ring, scaledCoeff_succ]
    constructor
    · rw [eulerProduct_succ q (n+1), ← mul_assoc]
      push_cast
      rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
      exact mul_le_mul ih.1 (add_le_add_right hb' 1) (by positivity)
        (mul_nonneg h1.le (realCoeff_nonneg (sq_nonneg _) _))
    · rw [eulerProduct_succ, ← mul_assoc]
      exact mul_le_mul ih.2 (add_le_add_right ha' 1) (by positivity)
        (mul_nonneg (sq_nonneg _) (eulerProduct_nonneg _ _))

/-- The finite-product tail costs at most exp(q²/n), by telescoping the
upper bound 1/(j+1)² ≤ 1/j-1/(j+1). -/
theorem eulerProduct_tail (q : ℝ) {k : ℕ} (hk : 0 < k) (s : ℕ) :
    eulerProduct q (k+s) ≤ eulerProduct q k * exp (q^2/(k:ℝ) - q^2/((k+s:ℕ):ℝ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    set j := k+s
    have hj : (0:ℝ)<(j:ℝ) := by exact_mod_cast (show 0<j by dsimp [j]; omega)
    have hj1 : (0:ℝ)<(j:ℝ)+1 := by positivity
    have hdiff : q^2/((j:ℝ)+1)^2 ≤ q^2/(j:ℝ)-q^2/((j:ℝ)+1) := by
      have h : q^2/(j:ℝ)-q^2/((j:ℝ)+1) = q^2/((j:ℝ)*((j:ℝ)+1)) := by
        field_simp [hj.ne', hj1.ne']
        ring
      rw [h]
      apply div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hj hj1)
      nlinarith
    have hfac : 1+q^2/((j:ℝ)+1)^2 ≤ exp (q^2/(j:ℝ)-q^2/((j:ℝ)+1)) :=
      (by linarith [Real.add_one_le_exp (q^2/((j:ℝ)+1)^2)] :
        1+q^2/((j:ℝ)+1)^2 ≤ exp (q^2/((j:ℝ)+1)^2)) |>.trans (Real.exp_le_exp.mpr hdiff)
    change eulerProduct q (j+1) ≤ _
    rw [eulerProduct_succ]
    refine (mul_le_mul ih hfac (by positivity) (mul_nonneg (eulerProduct_nonneg _ _) (exp_pos _).le)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    change q^2/(k:ℝ)-q^2/(j:ℝ)+(q^2/(j:ℝ)-q^2/((j:ℝ)+1)) =
      q^2/(k:ℝ)-q^2/((j+1:ℕ):ℝ)
    push_cast
    ring

theorem realProfile_summable {q w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) :
    Summable (fun n : ℕ => realCoeff (q^2) n * w^n) := by
  apply Complex.summable_ofReal.mp
  have hw' : ‖(w:ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  simpa [coeff_at_zero] using profile_summable (sq_nonneg q) (p:=0) (by norm_num) hw'

theorem realProfile_upper {q w L : ℝ} (hw : 0 ≤ w) (hw1 : w < 1)
    (hb : ∀ n, eulerProduct q n ≤ L) :
    realProfile (q^2) w ≤ 1+q^2*L*(-log (1-w)) := by
  have hs := realProfile_summable (q:=q) hw hw1
  have hl := Real.hasSum_pow_div_log_of_abs_lt_one (abs_of_nonneg hw ▸ hw1)
  rw [realProfile, hs.tsum_eq_zero_add]
  simp only [realCoeff, pow_zero, mul_one]
  apply add_le_add_right
  rw [← (hl.mul_left (q^2*L)).tsum_eq]
  apply ((summable_nat_add_iff 1).2 hs).tsum_le_tsum _ (hl.mul_left _).summable
  intro n
  have hn : (0:ℝ)<(n:ℝ)+1 := by positivity
  have ha := (scaledCoeff_bounds q n).2.trans (mul_le_mul_of_nonneg_left (hb n) (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_right ha (pow_nonneg hw (n+1))
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hn).2
  convert hh using 1; ring

end ABCFormal.PoschlSeries
