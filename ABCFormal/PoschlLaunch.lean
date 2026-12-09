import ABCFormal.PoschlConfluence
import ABCFormal.PoschlODE

/-! Quantitative data on the outer flank of the Pöschl–Teller barrier. -/
noncomputable section
namespace ABCFormal.PoschlLaunch
open Filter Set Complex ABCFormal.PoschlConfluence ABCFormal.PoschlSeries
open scoped Topology

def launchPoint (B q : ℝ) := B + Real.log (q/Real.sqrt (1/8))
private abbrev z₀ : ℝ := 1/8

set_option maxHeartbeats 800000 in
private theorem bessel_bounds (p : ℝ) :
    ‖besselFactor z₀ p - 1‖ ≤ 1/7 ∧
    ‖besselMoment z₀ p - besselTerm z₀ p 1‖ ≤ 1/56 ∧
    ‖besselTerm z₀ p 1‖ ≤ 1/8 := by
  let b := besselTerm z₀ (p:ℂ)
  let d := fun n : ℕ => ((n:ℂ)+1)-I*(p:ℂ)
  have hd (n : ℕ) : 1 ≤ ‖d n‖ := by
    have h := Complex.re_le_norm (d n)
    simp [d,Complex.mul_re] at h
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hN (n : ℕ) : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)
  have hstep (n : ℕ) : ((n:ℂ)+1)*b (n+1) = b n*(z₀:ℂ)/d n := by
    change ((n:ℂ)+1)*((b n*(z₀:ℂ))/(((n:ℂ)+1)*d n)) = b n*(z₀:ℂ)/d n
    have hne : d n ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hd n))
    field_simp [hN n,hne]
  have hW (n : ℕ) : ‖((n:ℂ)+1)*b (n+1)‖ ≤ ‖b n‖*z₀ := by
    rw [hstep, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ z₀)]
    exact div_le_self (by positivity) (hd n)
  have hpow (n : ℕ) : ‖b n‖ ≤ z₀^n := by
    induction n with
    | zero => simp [b,besselTerm]
    | succ n ih =>
      have hh := hW n
      rw [norm_mul] at hh
      have hn : 1 ≤ ‖(n:ℂ)+1‖ := by
        have hn' : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by norm_cast
        rw [hn']; linarith [Nat.cast_nonneg (α:=ℝ) n]
      exact ((le_mul_of_one_le_left (norm_nonneg _) hn).trans hh).trans
        (by simpa only [pow_succ] using mul_le_mul_of_nonneg_right ih (by norm_num : 0 ≤ z₀))
  have hm (n : ℕ) : ‖(n:ℂ)*b n‖ ≤ z₀^n := by
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.cast_succ,pow_succ]
      exact (hW n).trans (mul_le_mul_of_nonneg_right (hpow n) (by norm_num))
  have hgeom := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ z₀) (by norm_num : z₀ < 1)
  have hsb := Summable.of_norm_bounded hgeom.summable hpow
  have hsm := Summable.of_norm_bounded hgeom.summable hm
  have hg1 : HasSum (fun n : ℕ => z₀^(n+1)) (1/7:ℝ) := by
    convert hgeom.mul_right z₀ using 1
    · funext n; exact pow_succ _ _
    · norm_num [z₀]
  have hg2 : HasSum (fun n : ℕ => z₀^(n+1+1)) (1/56:ℝ) := by
    convert hg1.mul_right z₀ using 1
    · funext n; exact pow_succ _ _
    · norm_num [z₀]
  have hH : besselFactor z₀ p - 1 = ∑' n : ℕ, b (n+1) := by
    change (∑' n, b n)-1=_
    rw [hsb.tsum_eq_zero_add]
    simp [b,besselTerm]
  have hM : besselMoment z₀ p - b 1 = ∑' n : ℕ, ((n+1+1:ℕ):ℂ)*b (n+1+1) := by
    change (∑' n:ℕ, (n:ℂ)*b n)-b 1=_
    rw [hsm.tsum_eq_zero_add]
    have hshift : Summable (fun n:ℕ => ((n+1:ℕ):ℂ)*b (n+1)) := (summable_nat_add_iff (f:=fun n:ℕ => (n:ℂ)*b n) 1).mpr hsm
    rw [hshift.tsum_eq_zero_add]
    simp
  rw [hH,hM]
  exact ⟨tsum_of_norm_bounded hg1 (fun n => hpow (n+1)),
    tsum_of_norm_bounded hg2 (fun n => hm (n+1+1)), by simpa only [b,pow_one] using hpow 1⟩

private theorem launch_constants {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1/2) :
    6/7 ≤ ‖besselFactor z₀ p‖ ∧
    1/20 < (besselMoment z₀ p / besselFactor z₀ p).re := by
  let H := besselFactor z₀ p
  let M := besselMoment z₀ p
  let a := besselTerm z₀ p 1
  obtain ⟨hH,hM,ha⟩ := bessel_bounds p
  have hHl : 6/7 ≤ ‖H‖ := by
    have h := norm_sub_norm_le (1:ℂ) H
    rw [norm_one,norm_sub_rev] at h
    change ‖H-1‖ ≤ _ at hH
    linarith
  have hn : H ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hHl)
  have hare : (1/10 : ℝ) ≤ a.re := by
    have hpos : 0 < 1+p*p := by nlinarith [sq_nonneg p]
    have hval : a.re = (1/8:ℝ)/(1+p*p) := by
      simp [a,besselTerm,z₀,Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    rw [hval, le_div_iff₀ hpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (by linarith : 0 ≤ 1/2+p)]
  have he : M/H-a = ((M-a)-a*(H-1))/H := by field_simp; ring
  have hnorm : ‖M/H-a‖ ≤ 1/24 := by
    rw [he,norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)]
    have h := norm_sub_le (M-a) (a*(H-1))
    rw [norm_mul] at h
    have hh := mul_le_mul ha hH (norm_nonneg _) (by norm_num)
    change ‖M-a‖ ≤ _ at hM
    change ‖a‖*‖H-1‖ ≤ _ at hh
    linarith
  have h := Complex.re_le_norm (a-M/H)
  rw [Complex.sub_re,norm_sub_rev] at h
  exact ⟨hHl,by linarith⟩

theorem launch_argument (B : ℝ) {q : ℝ} (hq : 0 < q) :
    wallArgument B (launchPoint B q) = smallArgument (1/8) q := by
  have hz : 0 < Real.sqrt (1/8) := by positivity
  have hqz := div_pos hq hz
  have hpow := Real.sq_sqrt (by norm_num : 0 ≤ (1/8:ℝ))
  unfold launchPoint wallArgument smallArgument
  rw [add_sub_cancel_left, two_mul,Real.exp_add,Real.exp_log hqz]
  rw [← sq, div_pow, hpow]
  field_simp; ring

/-- The inward derivative is positive and the phase-removed launch modulus
is bounded below along every momentum path tending to a low positive energy. -/
theorem launch_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1/2) {P : ℝ → ℂ}
    (hP : Tendsto P atTop (𝓝 (p:ℂ))) (B : ℝ → ℝ) :
    ∀ᶠ q : ℝ in atTop,
      let x := launchPoint (B q) q
      let f := rightJost (q^2) (B q) (P q) x
      let v := rightJostSlope (q^2) (B q) (P q) x
      (1/2:ℝ) ≤ ‖f/Complex.exp (I*P q*x)‖ ∧ 0 < (-v/f).re := by
  let H := besselFactor z₀ p
  let M := besselMoment z₀ p
  let w := smallArgument z₀
  let h := fun q : ℝ => profile (q^2) (P q) (w q)
  let m := fun q : ℝ => moment 1 (q^2) (P q) (w q)
  have hlim : Tendsto h atTop (𝓝 H) := hypergeometric_bessel_confluence (by norm_num) (by norm_num) hP
  have mlim : Tendsto m atTop (𝓝 M) := by
    simpa only [m,w,moment,term,pow_one,mul_assoc] using
      bessel_moment_confluence (z:=z₀) (by norm_num) (by norm_num : -(1/2:ℝ)<(p:ℂ).im) hP
  obtain ⟨hH,hM⟩ := launch_constants hp0 hp
  change 6/7 ≤ ‖H‖ at hH
  change 1/20 < (M/H).re at hM
  have hn : H ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hH)
  have wlim : Tendsto w atTop (𝓝 0) := by
    have ht := tendsto_atTop_add_const_right atTop z₀
      (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0) : Tendsto (fun q:ℝ=>q^2) atTop atTop)
    change Tendsto (fun q : ℝ => z₀/(q^2+z₀)) atTop (𝓝 0)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul z₀
  have wc : Tendsto (fun q : ℝ => (w q:ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto _).comp wlim
  have sLim := ((hP.const_mul I).add (((wc.sub_const 1).const_mul 2).mul (mlim.div hlim hn))).neg
  have hx : 0 < (-(I*(p:ℂ)+(2*((0:ℂ)-1))*(M/H))).re := by
    simp only [zero_sub,mul_neg,mul_one,neg_add_rev,neg_mul,neg_neg,Complex.add_re,
      Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.neg_re] 
    norm_num
    linarith
  have he := (Complex.continuous_re.continuousAt.tendsto.comp sLim).eventually (Ioi_mem_nhds hx)
  filter_upwards [he,hlim.eventually_ne hn,hlim.norm.eventually_const_le (by linarith : 1/2 < ‖H‖),
    eventually_gt_atTop (0:ℝ)] with q hs hne hsize hq
  let X := launchPoint (B q) q
  let e := Complex.exp (I*P q*X)
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hval : rightJost (q^2) (B q) (P q) X = e*h q := by
    unfold rightJost; rw [launch_argument (B q) hq]
  have hd : rightJostSlope (q^2) (B q) (P q) X =
      e*(I*P q*h q + (2*((w q:ℂ)-1))*m q) := by
    change e*(I*P q*moment 0 (q^2) (P q) (wallArgument (B q) X) +
      (2*((wallArgument (B q) X:ℂ)-1))*moment 1 (q^2) (P q) (wallArgument (B q) X))=_
    rw [moment_zero,launch_argument (B q) hq]
  change 1/2 ≤ ‖rightJost (q^2) (B q) (P q) X / e‖ ∧
    0 < (-rightJostSlope (q^2) (B q) (P q) X / rightJost (q^2) (B q) (P q) X).re
  rw [hval,hd]
  refine ⟨by simpa [he0] using hsize, ?_⟩
  have hid : -(e*(I*P q*h q+2*((w q:ℂ)-1)*m q))/(e*h q) =
      -(I*P q+2*((w q:ℂ)-1)*(m q/h q)) := by field_simp
  rw [hid]
  exact hs

end ABCFormal.PoschlLaunch
