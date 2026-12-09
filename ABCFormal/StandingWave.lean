import ABCFormal.PoschlGreen
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The wall interference term in the two-wave reduction of Appendix C.
The two diagonal travelling-wave products alone have a nonzero value at
the wall. A pure exponential plateau also restricts direct Laplace transforms. -/
noncomputable section
namespace ABCFormal.StandingWave
open Complex MeasureTheory Set Real
open scoped ComplexConjugate

def forward (a : ℂ) (k x : ℝ) := a*Complex.exp (I*(k:ℂ)*x)
def backward (b : ℂ) (k x : ℝ) := b*Complex.exp (-I*(k:ℂ)*x)
def standing (a b : ℂ) (k x : ℝ) := forward a k x+backward b k x

/-- For a nontrivial Dirichlet standing wave the diagonal-only expression
in (C21)–(C22) cannot equal the physical kernel at x=y=0. -/
theorem wall_diagonal_mismatch (a b : ℂ) (k : ℝ) (ha : a≠0) (hw : standing a b k 0=0) :
    standing a b k 0*conj (standing a b k 0) ≠
      forward a k 0*conj (forward a k 0)+backward b k 0*conj (backward b k 0) := by
  rw [hw,zero_mul]
  simp only [forward,backward,ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  intro h
  have hh := congrArg Complex.re h
  simp only [zero_re,add_re,mul_conj,ofReal_re] at hh
  linarith [Complex.normSq_pos.mpr ha,Complex.normSq_nonneg b]

end ABCFormal.StandingWave
