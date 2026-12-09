import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! The outgoing Gauss series for the translated Pöschl–Teller potential.
The height parameter is g (the potential is g sech²(x-B)). The ratio
of consecutive coefficients comes from a+b=1, ab=g, c=1-ip. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set
open scoped Topology

def numerator (g : ℝ) (n : ℕ) : ℝ := (n : ℝ)^2 + n + g

def coeff (g : ℝ) (p : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => coeff g p n * (numerator g n : ℂ) /
      (((n : ℂ)+1) * ((n : ℂ)+1-Complex.I*p))

def major (g : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => major g n * numerator g n / (((n:ℝ)+1)*((n:ℝ)+1/2))

private theorem major_nonneg {g : ℝ} (hg : 0 ≤ g) : ∀ n, 0 ≤ major g n := by
  intro n
  induction n with
  | zero => simp [major]
  | succ n ih => simp only [major, numerator]; positivity

private theorem numerator_nonneg {g : ℝ} (hg : 0 ≤ g) (n : ℕ) :
    0 ≤ numerator g n := by unfold numerator; positivity

private theorem den_lower {p : ℂ} (hp : ‖p‖ ≤ 1/2) (n : ℕ) :
    (n : ℝ)+1/2 ≤ ‖(n:ℂ)+1-Complex.I*p‖ := by
  have h := norm_sub_norm_le ((n:ℂ)+1) (Complex.I*p)
  have h1 : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    have h : (n:ℂ)+1 = ((n+1:ℝ):ℂ) := by push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [h1, norm_mul, Complex.norm_I, one_mul] at h
  linarith

theorem den_ne {p : ℂ} (hp : ‖p‖ ≤ 1/2) (n : ℕ) :
    (n:ℂ)+1-Complex.I*p ≠ 0 := by
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (by positivity : (0:ℝ)<(n:ℝ)+1/2) (den_lower hp n)

theorem coeff_bound {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) :
    ∀ n, ‖coeff g p n‖ ≤ major g n := by
  intro n
  induction n with
  | zero => simp [coeff, major]
  | succ n ih =>
    have h1 : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
      have h : (n:ℂ)+1 = ((n+1:ℝ):ℂ) := by push_cast; rfl
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [coeff, major, norm_div, norm_mul, h1, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (numerator_nonneg hg n)]
    exact div_le_div₀ (mul_nonneg (major_nonneg hg _) (numerator_nonneg hg _))
      (mul_le_mul_of_nonneg_right ih (numerator_nonneg hg _)) (by positivity)
      (mul_le_mul_of_nonneg_left (den_lower hp n) (by positivity))

theorem major_bounded {g : ℝ} (hg : 0 ≤ g) : ∃ M, ∀ n, major g n ≤ M := by
  obtain ⟨N,hN⟩ := exists_nat_ge (2*g)
  let M := ∑ j ∈ Finset.range (N+1), major g j
  have low : ∀ j ≤ N, major g j ≤ M := by
    intro j hj
    exact Finset.single_le_sum (f := major g) (fun i _ => major_nonneg hg i)
      (Finset.mem_range.mpr (by omega : j < N+1))
  refine ⟨M, ?_⟩
  intro n
  induction n with
  | zero => exact low 0 (Nat.zero_le _)
  | succ n ih =>
    by_cases hn : n+1 ≤ N
    · exact low (n+1) hn
    · have hn' : (N:ℝ) ≤ n := by exact_mod_cast (show N≤n by omega)
      have hrat : numerator g n ≤ ((n:ℝ)+1)*((n:ℝ)+1/2) := by
        unfold numerator
        nlinarith
      apply le_trans _ ih
      rw [major]
      exact (div_le_iff₀ (by positivity)).mpr
        (mul_le_mul_of_nonneg_left hrat (major_nonneg hg _))

def profile (g : ℝ) (p w : ℂ) : ℂ := ∑' n : ℕ, coeff g p n * w^n

theorem coeff_continuous (g : ℝ) (n : ℕ) :
    ContinuousOn (fun p : ℂ => coeff g p n) {p | ‖p‖ ≤ 1/2} := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact (ih.mul continuousOn_const).div
      (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
      (fun p hp => mul_ne_zero (by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)) (den_ne hp n))

theorem profile_summable {g : ℝ} (hg : 0 ≤ g) {p w : ℂ} (hp : ‖p‖ ≤ 1/2)
    (hw : ‖w‖ < 1) : Summable (fun n : ℕ => coeff g p n * w^n) := by
  obtain ⟨M,hM⟩ := major_bounded hg
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left M)
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right ((coeff_bound hg hp n).trans (hM n)) (by positivity)

theorem profile_continuousOn {g : ℝ} (hg : 0 ≤ g) {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (fun p : ℂ => profile g p w) {p | ‖p‖ ≤ 1/2} := by
  obtain ⟨M,hM⟩ := major_bounded hg
  have h : ContinuousOn (fun p : ℂ => profile g p w) {p | ‖p‖ ≤ 1/2} := by
    apply continuousOn_tsum (u := fun n : ℕ => M * ‖w‖^n)
    · intro n; exact (coeff_continuous g n).mul continuousOn_const
    · exact (summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left M
    · intro n p hp
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right ((coeff_bound hg hp n).trans (hM n)) (by positivity)
  exact h

def realCoeff (g : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => realCoeff g n * numerator g n / (((n:ℝ)+1)^2)

theorem coeff_at_zero (g : ℝ) (n : ℕ) : coeff g 0 n = (realCoeff g n : ℂ) := by
  induction n with
  | zero => simp [coeff, realCoeff]
  | succ n ih => simp [coeff, realCoeff, ih, pow_two]

theorem realCoeff_nonneg {g : ℝ} (hg : 0 ≤ g) (n : ℕ) : 0 ≤ realCoeff g n := by
  induction n with
  | zero => simp [realCoeff]
  | succ n ih => simp only [realCoeff]; exact div_nonneg (mul_nonneg ih (numerator_nonneg hg n)) (sq_nonneg _)

theorem profile_zero_ge_one {g w : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) (hw1 : w < 1) :
    1 ≤ (profile g 0 w).re := by
  have hw' : ‖(w:ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  have hc := profile_summable hg (p:=0) (by norm_num) hw'
  have ht : Summable (fun n : ℕ => realCoeff g n * w^n) := by
    apply Complex.summable_ofReal.mp
    simpa [coeff_at_zero] using hc
  have h : profile g 0 w = ((∑' n : ℕ, realCoeff g n * w^n : ℝ) : ℂ) := by
    simp [profile, Complex.ofReal_tsum, coeff_at_zero]
  rw [h, Complex.ofReal_re]
  simpa [realCoeff] using ht.le_tsum 0 (fun n _ => mul_nonneg (realCoeff_nonneg hg n) (pow_nonneg hw _))

/-- w=(1-tanh(x-B))/2 in its logistic form. -/
def wallArgument (B x : ℝ) : ℝ := 1 / (1 + Real.exp (2*(x-B)))

theorem wallArgument_mem (B x : ℝ) : 0 < wallArgument B x ∧ wallArgument B x < 1 := by
  have h := Real.exp_pos (2*(x-B))
  constructor
  · unfold wallArgument; positivity
  · unfold wallArgument; apply (div_lt_one (by positivity)).mpr; linarith

def realProfile (g w : ℝ) : ℝ := ∑' n : ℕ, realCoeff g n * w^n

theorem profile_zero_eq (g w : ℝ) : profile g 0 w = (realProfile g w : ℂ) := by
  simp [profile, realProfile, Complex.ofReal_tsum, coeff_at_zero]

theorem realProfile_strictMono {g : ℝ} (hg : 0 < g) :
    StrictMonoOn (realProfile g) (Ico (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hs {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) :
      Summable (fun n : ℕ => realCoeff g n * v^n) := by
    have hw : ‖(v:ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1] using hv.2
    have hc := profile_summable hg.le (p:=0) (by norm_num) hw
    apply Complex.summable_ofReal.mp
    simpa [coeff_at_zero] using hc
  apply Summable.tsum_lt_tsum (i := 1) _ _ (hs hx) (hs hy)
  · intro n
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le _) (realCoeff_nonneg hg.le n)
  · simpa [realCoeff, numerator] using mul_lt_mul_of_pos_left hxy hg

theorem wallArgument_strictAnti (B : ℝ) : StrictAnti (wallArgument B) := by
  intro x y hxy
  have hexp : Real.exp (2*(x-B)) < Real.exp (2*(y-B)) :=
    Real.exp_lt_exp.mpr (by linarith only [hxy])
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [hexp])

end ABCFormal.PoschlSeries
