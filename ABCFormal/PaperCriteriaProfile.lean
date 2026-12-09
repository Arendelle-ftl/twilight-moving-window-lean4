import ABCFormal.ProfileTransferGrowth
import ABCFormal.ProfilePoleCap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The weighted Volterra estimate for the physical zero-energy column,
including finite jumps of the profile (Lemma 4.2). -/
noncomputable section
namespace ABCFormal.PaperCriteriaProfile
open Set MeasureTheory ProfileTransfer
open scoped Interval

/-- Realize a partition given only by its endpoints and continuous extensions
on the individual closed cells as the project's right-continuous transfer
profile. The value prescribed at the final endpoint is also preserved. -/
theorem finiteProfile_of_cells (x : ℕ → ℝ) (U : ℝ → ℝ) (n : ℕ)
    (ordered : ∀ i < n, x i ≤ x (i+1))
    (cells : ∀ i < n, ∃ f : ℝ → ℝ, ContinuousOn f (Icc (x i) (x (i+1))) ∧
      EqOn f U (Ico (x i) (x (i+1)))) :
    ∃ V : ℝ → ℝ, FiniteProfile V ∧ EqOn V U (Icc (x 0) (x n)) := by
  have left (j : ℕ) (hj : j ≤ n) :
      ∃ V : ℝ → ℝ, FiniteProfile V ∧ EqOn V U (Ico (x 0) (x j)) := by
    induction j with
    | zero =>
      exact ⟨fun _ => 0, .smooth continuous_const, fun _ ht => ((not_le_of_gt ht.2) ht.1).elim⟩
    | succ j ih =>
      have hjn : j < n := Nat.lt_of_succ_le hj
      obtain ⟨V, hV, eqV⟩ := ih hjn.le
      obtain ⟨f, cf, eqf⟩ := cells j hjn
      let clamp := fun t : ℝ => max (x j) (min (x (j+1)) t)
      have cc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
      have cm (t : ℝ) : clamp t ∈ Icc (x j) (x (j+1)) :=
        ⟨le_max_left .., max_le (ordered j hjn) (min_le_left ..)⟩
      let g := f ∘ clamp
      have cg : Continuous g := cf.comp_continuous cc cm
      refine ⟨fun t => if x j ≤ t then g t else V t, .glue (x j) hV cg, ?_⟩
      intro t ht
      by_cases h : x j ≤ t
      · have hh : clamp t = t := by simp [clamp, min_eq_right ht.2.le, max_eq_right h]
        simpa only [ite_eq_left h, g, Function.comp_apply, hh] using eqf (show t ∈ Ico _ _ from ⟨h, ht.2⟩)
      · simpa only [ite_eq_right h] using eqV (show t ∈ Ico _ _ from ⟨ht.1, lt_of_not_ge h⟩)
  obtain ⟨V, hV, eqV⟩ := left n le_rfl
  refine ⟨fun t => if x n ≤ t then U (x n) else V t, .glue (x n) hV continuous_const, ?_⟩
  intro t ht
  rcases ht.2.eq_or_lt with he|hlt
  · subst t
    simp
  · simpa only [ite_eq_right (not_le_of_gt hlt)] using eqV (show t ∈ Ico _ _ from ⟨ht.1,hlt⟩)

/-- The exact Volterra remainder controls the gain between any two points
of the barrier, even if its height vanishes at either endpoint. -/
theorem column_growth_weighted {U : ℝ → ℝ} (H : FiniteProfile U) {d : ℝ}
    (hU : ∀ x ∈ Icc 0 d, 0 ≤ U x) (q : ℝ) {u t : ℝ}
    (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ d) :
    c H q u * (1 + q ^ 2 * ∫ x in u..t, (t-x) * U x) ≤ c H q t := by
  let w := fun x : ℝ => (t-x) * U x
  have iw : IntervalIntegrable w volume u t :=
    (H.intervalIntegrable u t).continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  have iv : IntervalIntegrable (fun x => w x * c H q x) volume u t :=
    iw.mul_continuousOn (continuous_c H q).continuousOn
  have E := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f := fun x : ℝ => c H q x + (t-x)*v H q x)
    (f' := fun x : ℝ => q^2*(w x*c H q x)) hut
    ((continuous_c H q).add ((continuous_const.sub continuous_id).mul (continuous_v H q))).continuousOn
    (fun x _ => by
      have h := (c_right H q x).add
        (((hasDerivWithinAt_const x (Ici x) t).sub (hasDerivWithinAt_id x (Ici x))).mul
          (v_right H q x))
      exact (h.mono Ioi_subset_Ici_self).congr_deriv (by dsimp [w]; ring)) (iv.const_mul _)
  rw [intervalIntegral.integral_const_mul] at E
  simp only [sub_self, zero_mul, add_zero] at E
  obtain ⟨_, hv, hc, _⟩ := positive_monotone H hU q
  have I := intervalIntegral.integral_mono_on hut (iw.const_mul (c H q u)) iv (fun x hx => by
    have hxc := hc ⟨hu, hut.trans ht⟩ ⟨hu.trans hx.1, hx.2.trans ht⟩ hx.1
    have hw : 0 ≤ w x := mul_nonneg (sub_nonneg.mpr hx.2) (hU x ⟨hu.trans hx.1, hx.2.trans ht⟩)
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hxc hw)
  rw [intervalIntegral.integral_const_mul] at I
  have h0 := mul_nonneg (sub_nonneg.mpr hut) (hv u ⟨hu, hut.trans ht⟩)
  have hI := mul_le_mul_of_nonneg_left I (sq_nonneg q)
  dsimp only [w] at hI
  nlinarith only [E, h0, hI]

/-- The Robin combination of two real transfer columns, expressed using the
positive column alone (equation (4.7)). -/
theorem robin_reduction {n dn s ds : ℝ → ℝ} {d x h : ℝ} (hx : x ∈ Icc 0 d)
    (cn : Continuous n) (cs : Continuous s)
    (yn : ∀ t ∈ Ioo 0 d, HasDerivWithinAt n (dn t) (Ioi t) t)
    (ys : ∀ t ∈ Ioo 0 d, HasDerivWithinAt s (ds t) (Ioi t) t)
    (W : ∀ t ∈ Icc 0 d, n t * ds t - s t * dn t = 1)
    (hn : ∀ t ∈ Icc 0 d, 0 < n t) :
    ProfilePoleCap.capLeft n dn s ds d h x =
      n x * (1 / n d + (dn d + h * n d) * ∫ t in x..d, 1 / n t ^ 2) := by
  have hs : Icc x d ⊆ Icc 0 d := Icc_subset_Icc hx.1 le_rfl
  have ho : Ioo x d ⊆ Ioo 0 d := Ioo_subset_Ioo hx.1 le_rfl
  have hd := right_mem_Icc.mpr (hx.1.trans hx.2)
  have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f := fun t => s t / n t) (f' := fun t => 1 / n t ^ 2) hx.2
    (cs.continuousOn.div cn.continuousOn (fun t ht => (hn t (hs ht)).ne'))
    (fun t ht => ((ys t (ho ht)).div (yn t (ho ht))
      (hn t (hs (Ioo_subset_Icc_self ht))).ne').congr_deriv (by
        rw [mul_comm (ds t), W t (hs (Ioo_subset_Icc_self ht))]))
    ((continuousOn_const.div (cn.pow 2).continuousOn
      (fun t ht => pow_ne_zero _ (hn t (hs ht)).ne')).intervalIntegrable_of_Icc hx.2)
  rw [H]
  unfold ProfilePoleCap.capLeft
  field_simp [(hn x hx).ne', (hn d hd).ne']
  linear_combination (norm := ring) n x * (W d hd)

end ABCFormal.PaperCriteriaProfile
