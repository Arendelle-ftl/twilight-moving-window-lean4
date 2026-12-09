import ABCFormal.Volterra
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Picard series for the normalized Dirichlet zero-energy solution. -/

noncomputable section
open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval

namespace ABCFormal

noncomputable def picardTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (initial : E) : ℕ → ℝ → E
  | 0 => fun _ => initial
  | n+1 => fun x => ∫ t in (0 : ℝ)..x, A t (picardTerm A initial n t)

/-- A locally bounded continuous linear system has a global classical solution,
constructed by its uniformly convergent Picard series on compact intervals. -/
theorem picard_evolution_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : ℝ → E →L[ℝ] E) (initial : E)
    (hc : ∀ f : ℝ → E, Continuous f → Continuous (fun x => A x (f x)))
    (bounds : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |x| ≤ R → ∀ e, ‖A x e‖ ≤ L*‖e‖) :
    let P := picardTerm A initial
    let f := fun x => ∑' n, P n x
    (f 0 = initial ∧ ∀ x, HasDerivAt f (A x (f x)) x) ∧
    ∀ {R L : ℝ}, 0 ≤ L → (∀ x, |x| ≤ R → ∀ e, ‖A x e‖ ≤ L*‖e‖) →
      ∀ n x, |x| ≤ R → ‖P n x‖ ≤ ‖initial‖*L^n*|x|^n/(n.factorial:ℝ) := by
  let P := picardTerm A initial
  have hCont (n : ℕ) : Continuous (P n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      exact continuous_iff_continuousAt.mpr fun x =>
        ((hc _ ih).integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  have hD (n : ℕ) (x : ℝ) : HasDerivAt (P (n+1)) (A x (P n x)) x :=
    ((hc _ (hCont n)).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hP {R L : ℝ} (hL : 0 ≤ L) (hb : ∀ x, |x| ≤ R → ∀ e, ‖A x e‖ ≤ L*‖e‖)
      (n : ℕ) (x : ℝ) (hx : |x| ≤ R) :
      ‖P n x‖ ≤ ‖initial‖ * L^n * |x|^n / (n.factorial : ℝ) := by
    induction n generalizing x with
    | zero => simp [P,picardTerm]
    | succ n ih =>
      let C := ‖initial‖ * L^(n+1) / (n.factorial : ℝ)
      have integrableR : IntervalIntegrable (fun x : ℝ => C * |x|^n) volume 0 x :=
        (continuous_const.mul (continuous_abs.pow n)).intervalIntegrable ..
      have integrableL : IntervalIntegrable (fun t : ℝ => ‖A t (P n t)‖) volume 0 x :=
        (hc _ (hCont n)).norm.intervalIntegrable ..
      calc
        ‖P (n+1) x‖ ≤ ∫ t in Ι (0 : ℝ) x, ‖A t (P n t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ t in Ι (0 : ℝ) x, C * |t|^n := by
          apply integral_mono_ae integrableL.def' integrableR.def'
          filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with t ht
          have h0 := (abs_nonneg x).trans hx
          have hxs := abs_le.mp hx
          have htR : |t| ≤ R := abs_le.mpr
            ⟨(le_min (by linarith) hxs.1).trans ht.1.le,ht.2.trans (max_le h0 hxs.2)⟩
          calc
            ‖A t (P n t)‖ ≤ L * ‖P n t‖ := hb _ htR _
            _ ≤ L * (‖initial‖ * L^n * |t|^n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih t htR) hL
            _ = C * |t|^n := by dsimp [C]; rw [pow_succ]; ring
        _ = C * (|x|^(n+1) / (n+1 : ℝ)) := by
          rw [MeasureTheory.integral_const_mul]
          simpa using congrArg (fun y : ℝ => C * y) (integral_pow_abs_sub_uIoc (a := 0) (b := x) (n := n))
        _ = ‖initial‖ * L^(n+1) * |x|^(n+1) / ((n+1).factorial : ℝ) := by
          dsimp [C]
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
  have hsum (x : ℝ) : Summable fun n => P n x := by
    obtain ⟨L,hL,hb⟩ := bounds |x|
    apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (L*|x|)).mul_left ‖initial‖)
    intro n
    simpa [mul_pow, mul_div_assoc, mul_assoc] using hP hL hb n x le_rfl
  let f := fun x => ∑' n, P n x
  have hsplit (x : ℝ) : f x = initial + ∑' n, P (n+1) x :=
    (hsum x).tsum_eq_zero_add
  refine ⟨⟨?_, ?_⟩, @hP⟩
  · change f 0 = initial
    rw [hsplit]
    simp [P, picardTerm]
  · intro x
    let R := |x| + 1
    obtain ⟨L,hL,hb⟩ := bounds R
    let major := fun n : ℕ => (L * ‖initial‖) * ((L * R)^n / (n.factorial : ℝ))
    have hmajor : Summable major := (Real.summable_pow_div_factorial _).mul_left _
    have hR : 0 < R := by dsimp [R]; positivity
    have hinside : x ∈ Ioo (-R) R := by
      dsimp [R]
      constructor <;> linarith [le_abs_self x, neg_le_abs x]
    have hsumtail : HasDerivAt (fun y => ∑' n, P (n+1) y) (∑' n, A x (P n x)) x := by
      apply hasDerivAt_tsum_of_isPreconnected hmajor isOpen_Ioo isPreconnected_Ioo
        (fun n t _ => hD n t) _ (show (0:ℝ) ∈ Ioo (-R) R from ⟨neg_lt_zero.mpr hR,hR⟩) _ hinside
      · intro n y hy
        have hyR : |y| ≤ R := (abs_lt.mpr hy).le
        calc
          ‖A y (P n y)‖ ≤ L * ‖P n y‖ := hb _ hyR _
          _ ≤ L * (‖initial‖ * L^n * |y|^n / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hP hL hb n y hyR) hL
          _ ≤ L * (‖initial‖ * L^n * R^n / (n.factorial : ℝ)) := by gcongr
          _ = major n := by dsimp [major]; rw [mul_pow]; ring
      · simp [P, picardTerm]
    have hfull := hsumtail.const_add initial
    exact (hfull.congr_deriv ((A x).map_tsum (hsum x)).symm).congr_of_eventuallyEq
      (Eventually.of_forall hsplit)

/-- Existence form of the Picard series theorem. -/
theorem exists_linear_evolution_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : ℝ → E →L[ℝ] E) (initial : E)
    (hc : ∀ f : ℝ → E, Continuous f → Continuous (fun x => A x (f x)))
    (bounds : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |x| ≤ R → ∀ e, ‖A x e‖ ≤ L*‖e‖) :
    ∃ f : ℝ → E, f 0 = initial ∧ ∀ x, HasDerivAt f (A x (f x)) x := by
  exact ⟨fun x => ∑' n, picardTerm A initial n x,(picard_evolution_local A initial hc bounds).1⟩

/-- Existence of the regular Dirichlet solution on the full half-line
for every continuous real potential, with bounds only on compact intervals. -/
theorem exists_dirichletZeroSolution_of_continuous {V : ℝ → ℝ} (hcV : Continuous V) :
    ∃ u v : ℝ → ℝ, DirichletZeroSolution V u v := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun x => snd.prod (V x • fst)
  have hcA (f : ℝ → ℝ × ℝ) (hc : Continuous f) :
      Continuous (fun x => A x (f x)) := hc.snd.prodMk (hcV.mul hc.fst)
  have hb (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |x| ≤ R → ∀ w : ℝ × ℝ, ‖A x w‖ ≤ L*‖w‖ := by
    obtain ⟨M,hM⟩ := (isCompact_Icc (a:=-R) (b:=R)).bddAbove_image hcV.norm.continuousOn
    let L := max 1 M
    have hL : 0 ≤ L := zero_le_one.trans (le_max_left ..)
    refine ⟨L,hL,?_⟩
    intro x hx w
    change max ‖w.2‖ ‖V x * w.1‖ ≤ L * ‖w‖
    apply max_le
    · exact (norm_snd_le w).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
    · rw [norm_mul]
      exact mul_le_mul ((hM ⟨x,abs_le.mp hx,rfl⟩).trans (le_max_right ..)) (norm_fst_le w)
        (norm_nonneg _) hL
  obtain ⟨f, hf0, hd⟩ := exists_linear_evolution_local A (0,1) hcA hb
  have dfst (x : ℝ) : HasDerivAt (fun z => (f z).1) (f x).2 x :=
    fst.hasFDerivAt.comp_hasDerivAt x (hd x)
  have dsnd (x : ℝ) : HasDerivAt (fun z => (f z).2) (V x * (f x).1) x :=
    snd.hasFDerivAt.comp_hasDerivAt x (hd x)
  exact ⟨fun z => (f z).1, fun z => (f z).2,
    ⟨fun x _ => (dfst x).continuousAt.continuousWithinAt,
     fun x _ => (dsnd x).continuousAt.continuousWithinAt,
     by simp [hf0], by simp [hf0],
     fun x _ => (dfst x).hasDerivWithinAt, fun x _ => (dsnd x).hasDerivWithinAt⟩⟩

end ABCFormal
