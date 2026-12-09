import Twilight.ExponentialTailLp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A concrete free Dirichlet resolvent source

The explicit negative-energy Green formula solves `-u'' + u = h` and the
Dirichlet condition. Smooth compactly supported sources give smooth solutions
with exact exponential tails. No operator-range or regularity conclusion is
included among the hypotheses.
-/

noncomputable section
namespace Twilight
open MeasureTheory Set
open scoped Topology ContDiff

def freeGreenRightIntegral (h : ℝ → ℂ) (R x : ℝ) : ℂ :=
  ∫ t : ℝ in x..R, (Real.exp (-t) : ℂ) * h t

def freeGreenLeftIntegral (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ in (0)..x, (Real.sinh t : ℂ) * h t

/-- The free Dirichlet Green formula at the resolvent point -1. -/
def freeGreenSource (h : ℝ → ℂ) (R x : ℝ) : ℂ :=
  (Real.sinh x : ℂ) * freeGreenRightIntegral h R x +
    (Real.exp (-x) : ℂ) * freeGreenLeftIntegral h x

def freeGreenSourceSlope (h : ℝ → ℂ) (R x : ℝ) : ℂ :=
  (Real.cosh x : ℂ) * freeGreenRightIntegral h R x -
    (Real.exp (-x) : ℂ) * freeGreenLeftIntegral h x

private theorem freeGreen_exp_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => (Real.exp (-y) : ℂ)) (-(Real.exp (-x) : ℂ)) x := by
  simpa using (((hasDerivAt_id x).neg.exp).ofReal_comp)

private theorem freeGreen_exp_contDiff :
    ContDiff ℝ ∞ (fun x : ℝ => (Real.exp (-x) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_id.neg)

private theorem freeGreen_sinh_contDiff :
    ContDiff ℝ ∞ (fun x : ℝ => (Real.sinh x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp Real.contDiff_sinh

private theorem contDiff_intervalPrimitive {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ t : ℝ in a..x, f t) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (hf.continuous.integral_hasStrictDerivAt a x).hasDerivAt.differentiableAt, ?_⟩
  have he : deriv (fun x => ∫ t : ℝ in a..x, f t) = f :=
    funext (fun x => hf.continuous.deriv_integral f a x)
  rw [he]
  exact hf

theorem freeGreenRightIntegral_contDiff {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (R : ℝ) :
    ContDiff ℝ ∞ (freeGreenRightIntegral h R) := by
  have he : freeGreenRightIntegral h R =
      fun x => -(∫ t : ℝ in R..x, (Real.exp (-t) : ℂ) * h t) := by
    funext x
    exact intervalIntegral.integral_symm (f := fun t : ℝ => (Real.exp (-t) : ℂ) * h t) R x
  rw [he]
  exact (contDiff_intervalPrimitive (freeGreen_exp_contDiff.mul hh) R).neg

theorem freeGreenLeftIntegral_contDiff {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (freeGreenLeftIntegral h) :=
  contDiff_intervalPrimitive (freeGreen_sinh_contDiff.mul hh) 0

theorem freeGreenSource_contDiff {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (R : ℝ) :
    ContDiff ℝ ∞ (freeGreenSource h R) :=
  (freeGreen_sinh_contDiff.mul (freeGreenRightIntegral_contDiff hh R)).add
    (freeGreen_exp_contDiff.mul (freeGreenLeftIntegral_contDiff hh))

theorem freeGreenRightIntegral_hasDerivAt {h : ℝ → ℂ} (hh : Continuous h) (R x : ℝ) :
    HasDerivAt (freeGreenRightIntegral h R) (-((Real.exp (-x) : ℂ) * h x)) x := by
  have hc : Continuous (fun t : ℝ => (Real.exp (-t) : ℂ) * h t) :=
    freeGreen_exp_contDiff.continuous.mul hh
  have hd := (hc.integral_hasStrictDerivAt R x).hasDerivAt.neg
  convert hd using 1
  funext y
  exact intervalIntegral.integral_symm (f := fun t : ℝ => (Real.exp (-t) : ℂ) * h t) R y

theorem freeGreenLeftIntegral_hasDerivAt {h : ℝ → ℂ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (freeGreenLeftIntegral h) ((Real.sinh x : ℂ) * h x) x :=
  ((freeGreen_sinh_contDiff.continuous.mul hh).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem freeGreenSource_hasDerivAt {h : ℝ → ℂ} (hh : Continuous h) (R x : ℝ) :
    HasDerivAt (freeGreenSource h R) (freeGreenSourceSlope h R x) x := by
  have hS := (Real.hasDerivAt_sinh x).ofReal_comp
  have hE := freeGreen_exp_hasDerivAt x
  have hA := freeGreenRightIntegral_hasDerivAt hh R x
  have hB := freeGreenLeftIntegral_hasDerivAt hh x
  apply ((hS.mul hA).add (hE.mul hB)).congr_deriv
  dsimp [freeGreenSourceSlope]
  ring

theorem freeGreenSourceSlope_hasDerivAt {h : ℝ → ℂ} (hh : Continuous h) (R x : ℝ) :
    HasDerivAt (freeGreenSourceSlope h R) (freeGreenSource h R x - h x) x := by
  have hC := (Real.hasDerivAt_cosh x).ofReal_comp
  have hE := freeGreen_exp_hasDerivAt x
  have hA := freeGreenRightIntegral_hasDerivAt hh R x
  have hB := freeGreenLeftIntegral_hasDerivAt hh x
  have hce : ((Real.cosh x : ℂ) + (Real.sinh x : ℂ)) * (Real.exp (-x) : ℂ) = 1 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul, Real.cosh_add_sinh,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  apply ((hC.mul hA).sub (hE.mul hB)).congr_deriv
  dsimp [freeGreenSource]
  calc
    _ = (Real.sinh x : ℂ) * freeGreenRightIntegral h R x +
        (Real.exp (-x) : ℂ) * freeGreenLeftIntegral h x -
        (((Real.cosh x : ℂ) + (Real.sinh x : ℂ)) * (Real.exp (-x) : ℂ)) * h x := by ring
    _ = _ := by rw [hce, one_mul]

theorem freeGreenSource_deriv {h : ℝ → ℂ} (hh : Continuous h) (R : ℝ) :
    deriv (freeGreenSource h R) = freeGreenSourceSlope h R :=
  funext (fun x => (freeGreenSource_hasDerivAt hh R x).deriv)

theorem freeGreenSource_second_deriv {h : ℝ → ℂ} (hh : Continuous h) (R x : ℝ) :
    deriv (deriv (freeGreenSource h R)) x = freeGreenSource h R x - h x := by
  rw [freeGreenSource_deriv hh R]
  exact (freeGreenSourceSlope_hasDerivAt hh R x).deriv

/-- The differential equation holds everywhere, hence on the physical half-line. -/
theorem freeGreenSource_equation {h : ℝ → ℂ} (hh : Continuous h) (R x : ℝ) :
    -deriv (deriv (freeGreenSource h R)) x + freeGreenSource h R x = h x := by
  rw [freeGreenSource_second_deriv hh R x]
  ring

@[simp] theorem freeGreenSource_zero (h : ℝ → ℂ) (R : ℝ) : freeGreenSource h R 0 = 0 := by
  simp [freeGreenSource, freeGreenLeftIntegral]

theorem freeGreenRightIntegral_tail {h : ℝ → ℂ} {R x : ℝ}
    (hR : ∀ t, R ≤ t → h t = 0) (hx : R ≤ x) : freeGreenRightIntegral h R x = 0 := by
  unfold freeGreenRightIntegral
  calc
    _ = ∫ t : ℝ in x..R, (0 : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_ge hx] at ht
      simp [hR t ht.1]
    _ = 0 := by simp

theorem freeGreenLeftIntegral_tail {h : ℝ → ℂ} (hh : Continuous h) {R x : ℝ}
    (hR : ∀ t, R ≤ t → h t = 0) (hx : R ≤ x) :
    freeGreenLeftIntegral h x = freeGreenLeftIntegral h R := by
  have hc := freeGreen_sinh_contDiff.continuous.mul hh
  have hz : (∫ t : ℝ in R..x, (Real.sinh t : ℂ) * h t) = 0 := by
    calc
      _ = ∫ t : ℝ in R..x, (0 : ℂ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hx] at ht
        simp [hR t ht.1]
      _ = 0 := by simp
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 R) (hc.intervalIntegrable R x)
  simp only [Pi.mul_apply] at hi
  rw [hz, add_zero] at hi
  exact hi.symm

/-- Exact exponential tail, not an asymptotic hypothesis. -/
theorem freeGreenSource_tail {h : ℝ → ℂ} (hh : Continuous h) {R x : ℝ}
    (hR : ∀ t, R ≤ t → h t = 0) (hx : R ≤ x) :
    freeGreenSource h R x = (Real.exp (-x) : ℂ) * freeGreenLeftIntegral h R := by
  rw [freeGreenSource, freeGreenRightIntegral_tail hR hx,
    freeGreenLeftIntegral_tail hh hR hx, mul_zero, zero_add]

theorem freeGreenSource_deriv_tail {h : ℝ → ℂ} (hh : Continuous h) {R x : ℝ}
    (hR : ∀ t, R ≤ t → h t = 0) (hx : R ≤ x) :
    deriv (freeGreenSource h R) x = (Real.exp (-x) : ℂ) * (-freeGreenLeftIntegral h R) := by
  rw [freeGreenSource_deriv hh, freeGreenSourceSlope, freeGreenRightIntegral_tail hR hx,
    freeGreenLeftIntegral_tail hh hR hx]
  ring

theorem freeGreenSource_second_deriv_tail {h : ℝ → ℂ} (hh : Continuous h) {R x : ℝ}
    (hR : ∀ t, R ≤ t → h t = 0) (hx : R ≤ x) :
    deriv (deriv (freeGreenSource h R)) x =
      (Real.exp (-x) : ℂ) * freeGreenLeftIntegral h R := by
  rw [freeGreenSource_second_deriv hh, hR x hx, sub_zero, freeGreenSource_tail hh hR hx]

/-- Compact support supplies an actual positive cutoff for the source. -/
theorem compactSource_exists_positive_cutoff {h : ℝ → ℂ} (hc : HasCompactSupport h) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ x → h x = 0 := by
  obtain ⟨a, ha⟩ := hc.bddAbove
  refine ⟨max a 0 + 1, by positivity, ?_⟩
  intro x hx
  by_contra hn
  have ht : x ∈ tsupport h := subset_tsupport h (by exact hn)
  have hxa := ha ht
  have ham := le_max_left a (0 : ℝ)
  linarith

/-- The concrete Green solution belongs to the actual half-line L² space. -/
theorem freeGreenSource_memLp {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) {R : ℝ}
    (hR : 0 ≤ R) (hcut : ∀ x, R ≤ x → h x = 0) :
    MemLp (freeGreenSource h R) 2 halfLineMeasure :=
  continuous_memLp_two_of_exp_tail (freeGreenSource_contDiff hh R).continuous hR
    (fun _ hx => freeGreenSource_tail hh.continuous hcut hx)

theorem freeGreenSource_deriv_memLp {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) {R : ℝ}
    (hR : 0 ≤ R) (hcut : ∀ x, R ≤ x → h x = 0) :
    MemLp (deriv (freeGreenSource h R)) 2 halfLineMeasure := by
  have hc := (contDiff_infty_iff_deriv.mp (freeGreenSource_contDiff hh R)).2.continuous
  exact continuous_memLp_two_of_exp_tail hc hR
    (fun x hx => freeGreenSource_deriv_tail hh.continuous hcut hx)

theorem freeGreenSource_second_deriv_memLp {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) {R : ℝ}
    (hR : 0 ≤ R) (hcut : ∀ x, R ≤ x → h x = 0) :
    MemLp (deriv (deriv (freeGreenSource h R))) 2 halfLineMeasure := by
  have hc := (contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp (freeGreenSource_contDiff hh R)).2).2.continuous
  exact continuous_memLp_two_of_exp_tail hc hR
    (fun x hx => freeGreenSource_second_deriv_tail hh.continuous hcut hx)

/-- Every smooth compact source has an actual smooth Dirichlet solution of the
free shifted equation, with two derivatives in L². These are constructed facts,
not assumptions about the domain or range of a closed realization. -/
theorem exists_smooth_dirichlet_free_solution {h : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h) :
    ∃ u : ℝ → ℂ, ContDiff ℝ ∞ u ∧ u 0 = 0 ∧
      MemLp u 2 halfLineMeasure ∧ MemLp (deriv u) 2 halfLineMeasure ∧
      MemLp (deriv (deriv u)) 2 halfLineMeasure ∧
      ∀ x : ℝ, -deriv (deriv u) x + u x = h x := by
  obtain ⟨R, hR, hcut⟩ := compactSource_exists_positive_cutoff hcompact
  exact ⟨freeGreenSource h R, freeGreenSource_contDiff hh R, freeGreenSource_zero h R,
    freeGreenSource_memLp hh hR.le hcut, freeGreenSource_deriv_memLp hh hR.le hcut,
    freeGreenSource_second_deriv_memLp hh hR.le hcut, freeGreenSource_equation hh.continuous R⟩

end Twilight
