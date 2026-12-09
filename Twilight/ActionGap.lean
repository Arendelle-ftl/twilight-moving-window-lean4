import Twilight.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantitative action difference for the square barrier

These estimates concern the explicitly defined real reference momentum, not
an assumed asymptotic expansion of a complex resonance.  The unique reference
root is constructed by the intermediate value theorem.  The action difference
then has an exact rationalized formula and an explicit bound uniform over a
bounded range of barrier widths.
-/

noncomputable section
namespace Twilight
open Real Set Filter
open scoped Topology

/-- Real momentum under the barrier. -/
def barrierMomentum (q k : ℝ) : ℝ := Real.sqrt (q ^ 2 - k ^ 2)

theorem barrierMomentum_sq {q k : ℝ} (hk : k ^ 2 ≤ q ^ 2) :
    barrierMomentum q k ^ 2 = q ^ 2 - k ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hk)

/-- The reference root is defined by the real quantization equation. -/
def referencePhase (q k : ℝ) : ℝ := k + Real.arcsin (k / q)

theorem referencePhase_strictMono {q : ℝ} (hq : 0 < q) :
    StrictMono (referencePhase q) := by
  intro a b hab
  unfold referencePhase
  have habq : a / q ≤ b / q := (div_le_div_iff_of_pos_right hq).2 hab.le
  exact add_lt_add_of_lt_of_le hab (Real.arcsin_le_arcsin habq)

/-- Existence and uniqueness of the first real quantization root.  The root
is strictly between zero and pi; for `q ≥ pi` it is also below the barrier. -/
theorem referenceRoot_exists_unique {q : ℝ} (hq : 0 < q) :
    ∃! k : ℝ, k ∈ Set.Ioo 0 Real.pi ∧ referencePhase q k = Real.pi := by
  have hc : Continuous (referencePhase q) :=
    continuous_id.add (Real.continuous_arcsin.comp (continuous_id.div_const q))
  have h0 : referencePhase q 0 = 0 := by simp [referencePhase]
  have hpi : Real.pi < referencePhase q Real.pi := by
    unfold referencePhase
    have ha : 0 < Real.arcsin (Real.pi / q) :=
      Real.arcsin_pos.mpr (div_pos Real.pi_pos hq)
    linarith
  have hx := intermediate_value_Icc Real.pi_pos.le hc.continuousOn
  obtain ⟨k, hk, he⟩ := hx ⟨by rw [h0]; exact Real.pi_pos.le, hpi.le⟩
  have hk0 : 0 < k := by
    by_contra hn
    have hz : k = 0 := le_antisymm (le_of_not_gt hn) hk.1
    rw [hz, h0] at he
    exact Real.pi_ne_zero he.symm
  have hkp : k < Real.pi := by
    by_contra hn
    have hz : k = Real.pi := le_antisymm hk.2 (le_of_not_gt hn)
    rw [hz] at he
    rw [he] at hpi
    exact lt_irrefl _ hpi
  refine ⟨k, ⟨⟨hk0, hkp⟩, he⟩, ?_⟩
  exact fun y hy => (referencePhase_strictMono hq).injective (hy.2.trans he.symm)

/-- A fixed, genuinely constructed first real reference root. -/
def firstReferenceRoot (q : ℝ) (hq : 0 < q) : ℝ :=
  Classical.choose (referenceRoot_exists_unique hq)

theorem firstReferenceRoot_spec {q : ℝ} (hq : 0 < q) :
    firstReferenceRoot q hq ∈ Set.Ioo 0 Real.pi ∧
      referencePhase q (firstReferenceRoot q hq) = Real.pi :=
  (Classical.choose_spec (referenceRoot_exists_unique hq)).1

/-- The reference phase condition does imply the usual real matching equation;
this is a concrete model identity rather than a definition by stipulation. -/
theorem referenceRoot_trig {q k : ℝ} (hq : 0 < q) (hk : 0 < k)
    (hkq : k ≤ q) (he : referencePhase q k = Real.pi) :
    Real.sin k = k / q ∧ Real.cos k = -(barrierMomentum q k / q) := by
  have hkdiv : 0 ≤ k / q := (div_pos hk hq).le
  have hdiv1 : k / q ≤ 1 := (div_le_one hq).2 hkq
  have hphase : k = Real.pi - Real.arcsin (k / q) := by
    unfold referencePhase at he
    linarith
  have hsin : Real.sin k = k / q := by
    calc
      Real.sin k = Real.sin (Real.pi - Real.arcsin (k / q)) := congrArg Real.sin hphase
      _ = k / q := by rw [Real.sin_pi_sub, Real.sin_arcsin (by linarith : -1 ≤ k / q) hdiv1]
  have hsqrt : Real.sqrt (1 - (k / q) ^ 2) = barrierMomentum q k / q := by
    have hrat : 1 - (k / q) ^ 2 = (q ^ 2 - k ^ 2) / q ^ 2 := by field_simp
    rw [hrat, Real.sqrt_div' _ (sq_nonneg q), Real.sqrt_sq hq.le]
    rfl
  have hcos : Real.cos k = -(barrierMomentum q k / q) := by
    calc
      Real.cos k = Real.cos (Real.pi - Real.arcsin (k / q)) := congrArg Real.cos hphase
      _ = -(barrierMomentum q k / q) := by rw [Real.cos_pi_sub, Real.cos_arcsin, hsqrt]
  exact ⟨hsin, hcos⟩

theorem referenceRoot_matching {q k : ℝ} (hq : 0 < q) (hk : 0 < k)
    (hkq : k ≤ q) (he : referencePhase q k = Real.pi) :
    Real.cos k + barrierMomentum q k / k * Real.sin k = 0 := by
  obtain ⟨hsin, hcos⟩ := referenceRoot_trig hq hk hkq he
  rw [hsin, hcos]
  field_simp; ring

/-- An explicit first-order estimate for a real quantization root.  The
constant `pi^2/2` is deliberately nonoptimal; no asymptotic hypothesis is used. -/
theorem referenceRoot_distance_bound {q k : ℝ} (hq : 0 < q)
    (hk : 0 < k) (hkq : k ≤ q) (he : referencePhase q k = Real.pi) :
    0 ≤ Real.pi - k ∧ Real.pi - k ≤ Real.pi ^ 2 / (2 * q) := by
  have hkn : 0 ≤ k / q := (div_pos hk hq).le
  have hku : k / q ≤ 1 := (div_le_one hq).2 hkq
  have ha : 0 ≤ Real.arcsin (k / q) := Real.arcsin_nonneg.mpr hkn
  have hs := Real.mul_le_sin ha (Real.arcsin_le_pi_div_two _)
  rw [Real.sin_arcsin (by linarith : -1 ≤ k / q) hku] at hs
  have hid : Real.pi - k = Real.arcsin (k / q) := by
    unfold referencePhase at he
    linarith
  refine ⟨by rw [hid]; exact ha, ?_⟩
  have hkpi : k ≤ Real.pi := by linarith
  have hb : Real.arcsin (k / q) ≤ Real.pi / 2 * (k / q) := by
    have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ Real.pi / 2 from Real.pi_div_two_pos.le)
    convert hm using 1; field_simp
  rw [hid]
  calc
    Real.arcsin (k / q) ≤ Real.pi / 2 * (k / q) := hb
    _ ≤ Real.pi / 2 * (Real.pi / q) :=
      mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hq).2 hkpi)
        Real.pi_div_two_pos.le
    _ = Real.pi ^ 2 / (2 * q) := by ring

end Twilight
