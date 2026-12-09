import Twilight.EntireEnergy
import Twilight.TrigBounds
import Twilight.Model
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax

/-!
# Uniform complex threshold estimates for the actual model

The auxiliary square root is chosen with nonnegative real part.  Evenness
identifies its matching denominator with the original branch.  This makes
the estimates independent of a choice of branch cut.
-/

noncomputable section
namespace Twilight

def rightBarrierRoot (q : ℝ) (k : ℂ) : ℂ :=
  if 0 ≤ (barrierWaveNumber q k).re then barrierWaveNumber q k
  else -barrierWaveNumber q k

theorem rightBarrierRoot_re_nonneg (q : ℝ) (k : ℂ) :
    0 ≤ (rightBarrierRoot q k).re := by
  unfold rightBarrierRoot
  split_ifs with h
  · exact h
  · simp only [Complex.neg_re]
    linarith

theorem rightBarrierRoot_sq (q : ℝ) (k : ℂ) :
    rightBarrierRoot q k ^ 2 = (q : ℂ) ^ 2 - k ^ 2 := by
  unfold rightBarrierRoot
  split_ifs <;> simp only [neg_sq, barrierWaveNumber_sq]

/-- Exact square-root perturbation bound, valid for every complex k. -/
theorem rightBarrierRoot_gap {q : ℝ} (hq : 0 < q) (k : ℂ) :
    ‖rightBarrierRoot q k - (q : ℂ)‖ ≤ ‖k‖ ^ 2 / q := by
  let K := rightBarrierRoot q k
  have hK : K ^ 2 = (q : ℂ) ^ 2 - k ^ 2 := rightBarrierRoot_sq q k
  have hre : 0 ≤ K.re := rightBarrierRoot_re_nonneg q k
  have hden : q ≤ ‖K + (q : ℂ)‖ := by
    have h := Complex.re_le_norm (K + (q : ℂ))
    simp only [Complex.add_re, Complex.ofReal_re] at h
    linarith
  have hid : (K - (q : ℂ)) * (K + (q : ℂ)) = -(k ^ 2) := by
    calc
      _ = K ^ 2 - (q : ℂ) ^ 2 := by ring
      _ = _ := by rw [hK]; ring
  have hn := congrArg norm hid
  rw [norm_mul, norm_neg, norm_pow] at hn
  apply (le_div_iff₀ hq).2
  have hm := mul_le_mul_of_nonneg_left hden (norm_nonneg (K - (q : ℂ)))
  exact hm.trans_eq hn

end Twilight
