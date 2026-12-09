import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The two boundary values of the physical momentum. These globally
continuous parametrizations agree below threshold, and meet at zero. -/
noncomputable section
namespace ABCFormal.MovingBoundary
open Complex Set Filter
open scoped Topology

def energyPoint (E η : ℝ) : ℂ := (E:ℂ) + (η:ℂ)*I
def rootRe (E η : ℝ) := Real.sqrt ((‖energyPoint E η‖+E)/2)
def rootIm (E η : ℝ) := Real.sqrt ((‖energyPoint E η‖-E)/2)
def momentum (upper : Bool) (E η : ℝ) : ℂ :=
  ((if upper then rootRe E η else -rootRe E η : ℝ):ℂ) + (rootIm E η:ℂ)*I

theorem momentum_continuous (upper : Bool) : Continuous (fun w : ℝ × ℝ => momentum upper w.1 w.2) := by
  cases upper <;> unfold momentum rootRe rootIm energyPoint <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem momentum_im (upper : Bool) (E η : ℝ) : (momentum upper E η).im = rootIm E η := by
  simp [momentum]

theorem momentum_im_nonneg (upper : Bool) (E η : ℝ) : 0 ≤ (momentum upper E η).im := by
  rw [momentum_im]; exact Real.sqrt_nonneg _

theorem momentum_sq (upper : Bool) (E : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (momentum upper E η)^2 = energyPoint E (if upper then η else -η) := by
  let z := energyPoint E η
  have hre : z.re = E := by simp [z,energyPoint]
  have him : z.im = η := by simp [z,energyPoint]
  have hab := abs_re_le_norm z
  rw [hre] at hab
  have h₁ : rootRe E η ^2 = (‖z‖+E)/2 :=
    Real.sq_sqrt (by dsimp only [z] at *; linarith [neg_abs_le E])
  have h₂ : rootIm E η ^2 = (‖z‖-E)/2 :=
    Real.sq_sqrt (by linarith [le_abs_self E])
  have h₃ := Complex.sq_norm_sub_sq_re z
  rw [hre,him] at h₃
  have habs : (2*rootRe E η*rootIm E η)^2 = η^2 := by
    rw [mul_pow,mul_pow,h₁,h₂]; nlinarith only [h₃]
  have h₄ : 2*rootRe E η*rootIm E η = η := by
    have hn : 0 ≤ 2*rootRe E η*rootIm E η := by unfold rootRe rootIm; positivity
    exact (sq_eq_sq₀ hn hη).mp habs
  cases upper <;> apply Complex.ext <;> simp [momentum,energyPoint,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith only [h₁,h₂,h₄]

theorem momentum_im_pos (upper : Bool) (E : ℝ) {η : ℝ} (hη : 0 < η) : 0 < (momentum upper E η).im := by
  have h := congrArg Complex.im (momentum_sq upper E hη.le)
  have hne : (momentum upper E η).im ≠ 0 := by
    intro hz; cases upper <;> simp [energyPoint, pow_two,Complex.mul_im] at h <;> simp_all
  exact lt_of_le_of_ne (momentum_im_nonneg ..) hne.symm

theorem momentum_at_nonneg (upper : Bool) {E : ℝ} (hE : 0 ≤ E) :
    momentum upper E 0 = if upper then (Real.sqrt E:ℂ) else -(Real.sqrt E:ℂ) := by
  cases upper <;> simp [momentum,rootRe,rootIm,energyPoint,Real.norm_eq_abs,abs_of_nonneg hE,
    show (E+E)/2=E by ring]

theorem momentum_at_nonpos (upper : Bool) {E : ℝ} (hE : E ≤ 0) :
    momentum upper E 0 = (Real.sqrt (-E):ℂ)*I := by
  cases upper <;> simp [momentum,rootRe,rootIm,energyPoint,Real.norm_eq_abs,abs_of_nonpos hE,
    show (-E-E)/2 = -E by ring]

end ABCFormal.MovingBoundary
