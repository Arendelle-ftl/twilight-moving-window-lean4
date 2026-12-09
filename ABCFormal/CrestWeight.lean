import ABCFormal.PoschlSeries

/-! Positive crest weights and the ratio of adjacent terms. -/
noncomputable section
namespace ABCFormal.PoschlSeries

def crestWeight (q : ℝ) (n : ℕ) : ℝ := realCoeff (q^2) n*(1/2:ℝ)^n

theorem crest_weight_nonneg (q : ℝ) (n : ℕ) : 0≤crestWeight q n :=
  mul_nonneg (realCoeff_nonneg (sq_nonneg q) n) (by positivity)

theorem crest_weight_succ (q : ℝ) (n : ℕ) :
    crestWeight q (n+1) = crestWeight q n *
      (((n:ℝ)^2+n+q^2)/(2*((n:ℝ)+1)^2)) := by
  have eq (a b k x : ℝ) (hk : k≠0) : a*b/k^2*(x*(1/2)) = a*x*(b/(2*k^2)) := by field_simp
  rw [crestWeight,realCoeff,pow_succ]
  exact eq _ _ _ _ (by positivity : (n:ℝ)+1≠0)

end ABCFormal.PoschlSeries
