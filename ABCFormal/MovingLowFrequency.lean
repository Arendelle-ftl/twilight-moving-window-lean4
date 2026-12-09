import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace ABCFormal.MovingLow
theorem first_frequency {a p : ℝ} (ha : 0<a) (hp : p≠0) (hs : Real.sin (p*a)=0)
    (hl : 0≤4*p^3/a) (hu : 4*p^3/a ≤ 4*(4*((Real.pi/a))^3/a)) : p=(Real.pi/a) := by
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hs
  have hf := div_pos Real.pi_pos ha
  have hd : p=(n:ℝ)*(Real.pi/a) := by field_simp [ha.ne']; linarith
  let F := 4*((Real.pi/a))^3/a
  have hF : 0<F := by dsimp [F]; positivity
  have hc : 4*p^3/a=(n:ℝ)^3*F := by rw [hd]; dsimp [F]; ring
  rw [hc] at hl hu
  change _ ≤ 4*F at hu
  have hn0 := nonneg_of_mul_nonneg_left hl hF
  have hn4 := (mul_le_mul_iff_of_pos_right hF).mp hu
  have hnpos : 0<n := by
    by_contra! h
    rcases eq_or_lt_of_le h with he|he
    · simp [he] at hd
      exact hp hd
    · have hx : (n:ℝ)<0 := by exact_mod_cast he
      have hprod := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx.ne) hx
      exact (not_lt_of_ge hn0) (by simpa only [pow_succ] using hprod)
  have hlt : n<2 := by
    by_contra! hn'
    have hx : (2:ℝ)≤(n:ℝ) := by exact_mod_cast hn'
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hx 3
    linarith
  have : n=1 := by omega
  simpa [this] using hd

end ABCFormal.MovingLow
