import ABCFormal.PoschlFourier

/-! The outgoing Gauss expansion also controls arbitrarily large real
momenta. A lower bound on Im(p), independently of Re(p), controls every
denominator. Its first recurrence step gives inverse-momentum decay. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Complex
open scoped Topology

private theorem high_den {p : ℂ} (hp : -(1/2:ℝ) ≤ p.im) (n : ℕ) :
    (n:ℝ)+1/2 ≤ ‖(n:ℂ)+1-I*p‖ := by
  have h := Complex.re_le_norm ((n:ℂ)+1-I*p)
  simp [Complex.mul_re] at h
  linarith

private theorem high_nonzero {p : ℂ} (hp : -(1/2:ℝ) ≤ p.im) (n : ℕ) :
    (n:ℂ)+1-I*p ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (high_den hp n))

private theorem den_re (p : ℂ) (n : ℕ) : |p.re| ≤ ‖(n:ℂ)+1-I*p‖ := by
  simpa [Complex.mul_im] using Complex.abs_im_le_norm ((n:ℂ)+1-I*p)

private theorem coeff_ratio_norm {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : -(1/2:ℝ) ≤ p.im) (n : ℕ) :
    ‖coeff g p (n+1)‖ ≤ ‖coeff g p n‖ * numerator g n / (((n:ℝ)+1)*((n:ℝ)+1/2)) := by
  have hn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by norm_cast
  have hg' : 0 ≤ numerator g n := by unfold numerator; positivity
  simp only [coeff,norm_mul,norm_div,hn,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg hg']
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (high_den hp n) (by positivity))

theorem coeff_bound_strip {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : -(1/2:ℝ) ≤ p.im) (n : ℕ) :
    ‖coeff g p n‖ ≤ major g n := by
  induction n with
  | zero => simp [coeff,major]
  | succ n ih =>
    apply (coeff_ratio_norm hg hp n).trans
    unfold major
    have hn : 0 ≤ numerator g n := by unfold numerator; positivity
    gcongr

theorem coeff_weighted_strip {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : -(1/2:ℝ) ≤ p.im) (n : ℕ) :
    |p.re| * ‖coeff g p (n+1)‖ ≤ major g (n+1) := by
  induction n with
  | zero =>
    have hd := den_re p 0
    simp only [Nat.cast_zero,zero_add] at hd
    have hne : ‖1-I*p‖ ≠ 0 := by simpa using norm_ne_zero_iff.mpr (high_nonzero hp 0)
    simp [coeff,major,numerator,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg]
    have hh := mul_le_mul_of_nonneg_right hd (div_nonneg hg (norm_nonneg (1-I*p)))
    have hcancel : ‖1-I*p‖*(g/‖1-I*p‖)=g := by field_simp
    rw [hcancel] at hh
    linarith
  | succ n ih =>
    have hh := mul_le_mul_of_nonneg_left (coeff_ratio_norm hg hp (n+1)) (abs_nonneg p.re)
    apply hh.trans
    rw [mul_div_assoc',← mul_assoc]
    unfold major
    have hn : 0 ≤ numerator g (n+1) := by unfold numerator; positivity
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right ih hn

def upperHalfStrip := {p : ℂ | -(1/2:ℝ)<p.im}

theorem coeff_analytic_strip (g : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ => coeff g p n) upperHalfStrip := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    exact (ih.mul (differentiableOn_const _)).div
      ((differentiableOn_const _).mul ((differentiableOn_const _).sub
        ((differentiableOn_const _).mul differentiableOn_id)))
      (fun p hp => mul_ne_zero (by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0))
        (high_nonzero (le_of_lt hp) n))

theorem profile_analytic_strip {g : ℝ} (hg : 0 ≤ g) {w p : ℂ}
    (hw : ‖w‖ < 1) (hp : -(1/2:ℝ)<p.im) :
    AnalyticAt ℂ (fun q => profile g q w) p := by
  obtain ⟨M,hM⟩ := major_bounded hg
  have ho : IsOpen upperHalfStrip := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ (fun q => profile g q w) upperHalfStrip := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left M)
      (fun n => (coeff_analytic_strip g n).mul (differentiableOn_const _)) ho
    intro n p hp
    rw [Pi.mul_apply,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right ((coeff_bound_strip hg (le_of_lt hp) n).trans (hM n)) (by positivity)
  exact hdiff.analyticAt (ho.mem_nhds hp)

theorem rightJost_analytic_strip {g : ℝ} (hg : 0 ≤ g) (B x : ℝ) {p : ℂ} (hp : -(1/2:ℝ)<p.im) :
    AnalyticAt ℂ (fun q => rightJost g B q x) p := by
  apply AnalyticAt.mul
  · exact (Complex.differentiable_exp.analyticAt _).comp
      ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)
  · apply profile_analytic_strip hg _ hp
    simpa [Complex.norm_real,Real.norm_eq_abs, abs_of_pos (wallArgument_mem B x).1] using
      (wallArgument_mem B x).2

/-- Uniform O(1/|Re p|) remainder for the outgoing normalized wave on a
compact spatial window, or more generally wherever |w|≤r<1. -/
theorem outgoing_profile_tail {g r : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, ∀ p w : ℂ, -(1/2:ℝ) ≤ p.im → ‖w‖ ≤ r →
      |p.re| * ‖profile g p w-1‖ ≤ C := by
  obtain ⟨M,hM⟩ := major_bounded hg
  have hM0 : 0 ≤ M := (by norm_num [major] : 0 ≤ major g 0).trans (hM 0)
  have hgeo := hasSum_geometric_of_lt_one hr hr1
  refine ⟨(M*r)*(1-r)⁻¹,?_⟩
  intro p w hp hw
  have hs : Summable (fun n => coeff g p n*w^n) := by
    apply Summable.of_norm_bounded (hgeo.summable.mul_left M)
    intro n
    rw [norm_mul,norm_pow]
    exact mul_le_mul ((coeff_bound_strip hg hp n).trans (hM n))
      (pow_le_pow_left₀ (norm_nonneg _) hw n) (by positivity) hM0
  have hh : profile g p w-1 = ∑' n : ℕ, coeff g p (n+1)*w^(n+1) := by
    rw [profile,hs.tsum_eq_zero_add]; simp [coeff]
  rw [hh,show |p.re| = ‖(p.re:ℂ)‖ by simp, ← norm_mul, ← tsum_mul_left]
  apply tsum_of_norm_bounded (hgeo.mul_left (M*r))
  intro n
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,← mul_assoc]
  have h := mul_le_mul ((coeff_weighted_strip hg hp n).trans (hM _))
    (pow_le_pow_left₀ (norm_nonneg _) hw (n+1)) (by positivity) hM0
  convert h using 1; rw [pow_succ]; ring

end ABCFormal.PoschlSeries
