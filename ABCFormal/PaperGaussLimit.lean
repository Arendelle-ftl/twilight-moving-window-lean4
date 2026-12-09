import ABCFormal.PoschlDenominator
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Precise logarithmic boundary coefficient for the zero-energy Jost series.
The Euler sine product evaluates the coefficient directly from the recurrence. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set
open scoped Topology

/-- Abel means of a convergent sequence. The coefficients given to Abel's
limit theorem are the successive differences of the original sequence. -/
theorem abel_mean_limit {b : ℕ → ℝ} {A : ℝ} (hb : Tendsto b atTop (𝓝 A)) :
    Tendsto (fun w : ℝ => (1-w) * (∑' n : ℕ, b n*w^n)) (𝓝[<] 1) (𝓝 A) := by
  let f : ℕ → ℝ
    | 0 => b 0
    | n+1 => b (n+1) - b n
  have hf (n : ℕ) : ∑ j ∈ Finset.range (n+1), f j = b n := by
    induction n with
    | zero => simp [f]
    | succ n ih => rw [Finset.sum_range_succ,ih]; dsimp [f]; ring
  have hc : Tendsto (fun n => ∑ j ∈ Finset.range n, f j) atTop (𝓝 A) :=
    (tendsto_add_atTop_iff_nat 1).1 (hb.congr (fun n => (hf n).symm))
  apply (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hc).congr'
  have hpos : ∀ᶠ w : ℝ in 𝓝[<] 1, 0 < w :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  filter_upwards [hpos,self_mem_nhdsWithin] with w hw hw1
  change w < 1 at hw1
  obtain ⟨M,hM⟩ := hb.cauchySeq.isBounded_range.exists_norm_le
  have hs : Summable (fun n : ℕ => b n * w^n) := by
    apply Summable.of_norm_bounded (((hasSum_geometric_of_lt_one hw.le hw1).mul_left M).summable)
    intro n
    rw [norm_mul,Real.norm_eq_abs (w^n),abs_of_nonneg (pow_nonneg hw.le n)]
    exact mul_le_mul_of_nonneg_right (hM _ (mem_range_self n)) (pow_nonneg hw.le n)
  have ht := (summable_nat_add_iff 1).2 hs
  have hshift := hs.mul_right w
  have hdiff : Summable (fun n : ℕ => f (n+1)*w^(n+1)) :=
    (ht.sub hshift).congr (fun n => by dsimp [f]; ring)
  have hF : Summable (fun n : ℕ => f n*w^n) := (summable_nat_add_iff 1).1 hdiff
  rw [hF.tsum_eq_zero_add, show f 0=b 0 from rfl, pow_zero,mul_one]
  have hid : (fun n : ℕ => f (n+1)*w^(n+1)) =
      fun n => b (n+1)*w^(n+1) - (b n*w^n)*w := by funext n; dsimp [f]; ring
  rw [hid,ht.tsum_sub hshift, tsum_mul_right]
  have h0 := hs.tsum_eq_zero_add
  simp only [pow_zero,mul_one] at h0
  linarith [show (1-w)*(∑' n : ℕ,b n*w^n) =
    (∑' n : ℕ,b n*w^n) - (∑' n : ℕ,b n*w^n)*w by ring]

/-- A finite-product identity including the n=0 normalization. -/
private theorem threshold_product {g : ℝ} {z : ℂ} (hz : z*(1-z)=(g:ℂ)) (n : ℕ) :
    ((n:ℂ)+z)*(realCoeff g n:ℂ) =
      z * ∏ j ∈ Finset.range n, (1-z^2/((j:ℂ)+1)^2) := by
  induction n with
  | zero => simp [realCoeff]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, realCoeff]
    push_cast
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hg : (numerator g n:ℂ) = (n:ℂ)^2+n+z*(1-z) := by rw [hz]; simp [numerator]
    rw [hg]
    field_simp [hn]; ring

private theorem sin_half_line (μ : ℝ) :
    Complex.sin ((Real.pi:ℂ)*(1/2+(μ:ℂ)*Complex.I)) = (Real.cosh (Real.pi*μ):ℂ) := by
  rw [show (Real.pi:ℂ)*(1/2+(μ:ℂ)*Complex.I) =
    (Real.pi:ℂ)/2 + ((Real.pi*μ:ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.cos_mul_I]
  simp

theorem threshold_coeff_limit {q : ℝ} (hq : 1/2 < q) :
    Tendsto (fun n : ℕ => (n:ℝ)*realCoeff (q^2) n) atTop
      (𝓝 (Real.cosh (Real.pi * Real.sqrt (q^2-1/4))/Real.pi)) := by
  let μ := Real.sqrt (q^2-1/4)
  let z : ℂ := 1/2+(μ:ℂ)*Complex.I
  have hμ : μ^2=q^2-1/4 := Real.sq_sqrt (by nlinarith)
  have hz : z*(1-z)=((q^2:ℝ):ℂ) := by
    have h := congrArg Complex.ofReal hμ
    push_cast at h ⊢
    dsimp only [z]
    linear_combination h - (μ:ℂ)^2*Complex.I_sq
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hprod := (Complex.tendsto_euler_sin_prod z).div_const (Real.pi:ℂ)
  have hfac := tendsto_natCast_div_add_atTop z
  have hlim := hfac.mul hprod
  rw [one_mul,show Complex.sin ((Real.pi:ℂ)*z) = (Real.cosh (Real.pi*μ):ℂ)
    from sin_half_line μ] at hlim
  have hc : Tendsto (fun n : ℕ => (n:ℂ)*(realCoeff (q^2) n:ℂ)) atTop
      (𝓝 ((Real.cosh (Real.pi*μ):ℂ)/(Real.pi:ℂ))) := by
    apply hlim.congr
    intro n
    have hne : (n:ℂ)+z ≠ 0 := by
      intro hn
      have h := congrArg Complex.re hn
      simp [z,Complex.add_re,Complex.mul_re] at h
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    change ((n:ℂ)/((n:ℂ)+z))*((Real.pi*z* ∏ j ∈ Finset.range n,
        (1-z^2/((j:ℂ)+1)^2))/(Real.pi:ℂ)) = _
    rw [mul_assoc (Real.pi:ℂ) z, ← threshold_product hz]
    field_simp [hπ,hne]
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_natCast,
    Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hc

end ABCFormal.PoschlSeries
