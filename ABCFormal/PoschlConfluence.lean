import ABCFormal.PoschlSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! Confluence of the *left* Jost factor in the receding-wall geometry.
The limiting series is ₀F₁(;1-ip;μ²/4), the normalized modified Bessel-I
factor. This is one of the two factors in the wall connection formula. -/
noncomputable section
open Filter ABCFormal.PoschlSeries
open scoped Topology
namespace ABCFormal.PoschlConfluence

/-- Argument at the reflected wall for z=μ²/4. -/
def smallArgument (z q : ℝ) := z/(q^2+z)

def besselTerm (z : ℝ) (p : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => besselTerm z p n * (z:ℂ) / (((n:ℂ)+1)*((n:ℂ)+1-Complex.I*p))

def besselFactor (z : ℝ) (p : ℂ) := ∑' n, besselTerm z p n

private theorem lower_norm (p : ℂ) (hp : -(1/2:ℝ) ≤ p.im) (n : ℕ) :
    (n:ℝ)+1/2 ≤ ‖(n:ℂ)+1-Complex.I*p‖ := by
  have h := Complex.re_le_norm ((n:ℂ)+1-Complex.I*p)
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    sub_neg_eq_add] at h
  linarith

private theorem den_nonzero (p : ℂ) (hp : -(1/2:ℝ) ≤ p.im) (n : ℕ) :
    ((n:ℂ)+1)*((n:ℂ)+1-Complex.I*p) ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast (by positivity : (n:ℝ)+1≠0)) ?_
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (by positivity : (0:ℝ)<(n:ℝ)+1/2) (lower_norm _ hp _)

private theorem step (z q : ℝ) (p : ℂ) (n : ℕ) :
    coeff (q^2) p (n+1)*(smallArgument z q:ℂ)^(n+1) =
      (coeff (q^2) p n*(smallArgument z q:ℂ)^n)*
      (↑(numerator (q^2) n*smallArgument z q):ℂ)/
        (((n:ℂ)+1)*((n:ℂ)+1-Complex.I*p)) := by simp only [coeff,pow_succ,Complex.ofReal_mul]; ring

private theorem small_lim (z : ℝ) : Tendsto (smallArgument z) atTop (𝓝 0) := by
  have h := tendsto_atTop_add_const_right atTop z
    (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0) : Tendsto (fun q:ℝ=>q^2) atTop atTop)
  change Tendsto (fun q : ℝ => z / (q^2 + z)) atTop (𝓝 0)
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h).const_mul z

private theorem num_identity {z q : ℝ} (hz : 0 < z) (n : ℕ) :
    numerator (q^2) n * smallArgument z q =
      ((n:ℝ)^2+n-z)*smallArgument z q+z := by
  unfold numerator smallArgument
  field_simp [show q^2+z≠0 by positivity]
  ring

private theorem term_lim {z : ℝ} (hz : 0 < z) {P : ℝ → ℂ} {p : ℂ}
    (hp : -(1/2:ℝ) ≤ p.im) (hP : Tendsto P atTop (𝓝 p)) (n : ℕ) :
    Tendsto (fun q => coeff (q^2) (P q) n * (smallArgument z q:ℂ)^n)
      atTop (𝓝 (besselTerm z p n)) := by
  induction n with
  | zero => simp only [coeff,besselTerm,pow_zero,mul_one]; exact tendsto_const_nhds
  | succ n ih =>
    have hn : Tendsto (fun q : ℝ => numerator (q^2) n*smallArgument z q) atTop (𝓝 z) := by
      simpa only [num_identity hz, mul_zero,zero_add] using
        ((small_lim z).const_mul ((n:ℝ)^2+n-z)).add_const z
    simp only [step,besselTerm]
    exact (ih.mul (Complex.continuous_ofReal.tendsto _ |>.comp hn)).div
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (hP.const_mul Complex.I)))
      (den_nonzero p hp n)

private theorem term_bound {z q : ℝ} {p : ℂ} (hz : 0 < z) (hw : smallArgument z q ≤ 1/2)
    (hp : -(1/2:ℝ) ≤ p.im) (n : ℕ) :
    ‖coeff (q^2) p n * (smallArgument z q:ℂ)^n‖ ≤ major (2*z) n * (1/2:ℝ)^n := by
  have hw0 : 0 ≤ smallArgument z q := by unfold smallArgument; positivity
  have hsmall : q^2*smallArgument z q ≤ z := by
    unfold smallArgument
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg z]
  have hnum (m : ℕ) : numerator (q^2) m * smallArgument z q ≤ numerator (2*z) m / 2 := by
    unfold numerator
    have hb := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (m:ℝ)^2+m)
    linarith only [hb,hsmall,show ((m:ℝ)^2+m+q^2)*smallArgument z q =
      ((m:ℝ)^2+m)*smallArgument z q+q^2*smallArgument z q by ring]
  have hmaj (m : ℕ) : 0 ≤ major (2*z) m := by
    induction m with
    | zero => simp [major]
    | succ m hm => simp only [major,numerator]; positivity
  induction n with
  | zero => simp [coeff,major]
  | succ n ih =>
    have h1 : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
      rw [show (n:ℂ)+1=((n+1:ℝ):ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hn0 : 0 ≤ numerator (q^2) n*smallArgument z q := by unfold numerator; positivity
    rw [step,norm_div,norm_mul,norm_mul ((n:ℂ)+1),h1,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn0]
    have h := div_le_div₀ (mul_nonneg (mul_nonneg (hmaj n) (by positivity))
      (show 0 ≤ numerator (2*z) n/2 by unfold numerator; positivity))
      (mul_le_mul ih (hnum n) hn0 (mul_nonneg (hmaj n) (by positivity)))
      (show 0<(n+1:ℝ)*(n+1/2) by positivity)
      (mul_le_mul_of_nonneg_left (lower_norm p hp n) (by positivity))
    apply h.trans_eq
    rw [major,pow_succ]; ring

/-- Along every convergent momentum path inside the half-strip Im p > -1/2,
including arbitrary positive real momenta, the left Jost factor converges. -/
theorem hypergeometric_bessel_confluence {z : ℝ} (hz : 0 < z) {P : ℝ → ℂ} {p : ℂ}
    (hp : -(1/2:ℝ) < p.im) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun q => profile (q^2) (P q) (smallArgument z q)) atTop (𝓝 (besselFactor z p)) := by
  obtain ⟨M,hM⟩ := major_bounded (mul_nonneg (by norm_num) hz.le : 0 ≤ 2*z)
  have he := (Complex.continuous_im.tendsto p |>.comp hP).eventually
    (lt_mem_nhds hp)
  exact tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left M)
    (term_lim hz hp.le hP) (by
      filter_upwards [he,(small_lim z).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
        with q hq hw n
      exact (term_bound hz hw.le hq.le n).trans (mul_le_mul_of_nonneg_right (hM n) (by positivity)))

/-- First Euler moment of the limiting Bessel series. -/
def besselMoment (z : ℝ) (p : ℂ) : ℂ := ∑' n : ℕ, (n:ℂ)*besselTerm z p n

/-- Differentiated confluence. The extra power of n is summable against the
same uniform geometric majorant as for the value of the outgoing solution. -/
theorem bessel_moment_confluence {z : ℝ} (hz : 0 < z) {P : ℝ → ℂ} {p : ℂ}
    (hp : -(1/2:ℝ) < p.im) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun q => ∑' n : ℕ, (n:ℂ)*(coeff (q^2) (P q) n*(smallArgument z q:ℂ)^n))
      atTop (𝓝 (besselMoment z p)) := by
  obtain ⟨M,hM⟩ := major_bounded (mul_nonneg (by norm_num) hz.le : 0 ≤ 2*z)
  have he := (Complex.continuous_im.tendsto p |>.comp hP).eventually (lt_mem_nhds hp)
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=1/2) (by norm_num)
  have hS : Summable (fun n : ℕ => M*((n:ℝ)*(1/2:ℝ)^n)) := by simpa using hs.mul_left M
  exact tendsto_tsum_of_dominated_convergence hS (fun n => (term_lim hz hp.le hP n).const_mul (n:ℂ))
    (by
      filter_upwards [he,(small_lim z).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
        with q hq hw n
      rw [norm_mul,Complex.norm_natCast]
      have H := (term_bound hz hw.le hq.le n).trans (mul_le_mul_of_nonneg_right (hM n) (by positivity))
      convert mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α:=ℝ) n) using 1; ring)

/-- At B=log(2q/μ), the reflected logistic wall argument is exactly the
argument used in the confluence theorem. -/
theorem reflected_wall {μ q : ℝ} (hμ : 0<μ) (hq : 0<q) :
    wallArgument (-Real.log (2*q/μ)) 0 = smallArgument (μ^2/4) q := by
  have hv : 0 < 2*q/μ := by positivity
  rw [wallArgument, zero_sub,neg_neg,mul_comm (2:ℝ),Real.exp_mul, Real.exp_log hv]
  simp only [Real.rpow_two,smallArgument]
  field_simp
  ring

/-- The actual reflected-wall Gauss series in the fixed inner cavity scaling. -/
theorem reflected_wall_bessel_limit {μ : ℝ} (hμ : 0<μ) {P : ℝ → ℂ} {p : ℂ}
    (hp : -(1/2:ℝ)<p.im) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun q => profile (q^2) (P q) (wallArgument (-Real.log (2*q/μ)) 0))
      atTop (𝓝 (besselFactor (μ^2/4) p)) := by
  apply (hypergeometric_bessel_confluence (z:=μ^2/4) (by positivity) hp hP).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  rw [reflected_wall hμ hq]

end ABCFormal.PoschlConfluence
