import ABCFormal.PoschlDenominator

/-! Threshold Jost growth for the fixed-effective-cavity scaling B=log(c q). -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace ABCFormal.PoschlSeries

theorem realProfile_pos {g : ℝ} (hg : 0 ≤ g) (B : ℝ) :
    0 < realProfile g (wallArgument B 0) := by
  have h := profile_zero_ge_one hg (wallArgument_mem B 0).1.le (wallArgument_mem B 0).2
  rw [profile_zero_eq,Complex.ofReal_re] at h
  linarith

theorem wallProfile_mono {q : ℝ} (hq : 0 < q) : Monotone
    (fun B => realProfile (q^2) (wallArgument B 0)) := by
  intro a b hab
  apply (realProfile_strictMono (sq_pos_of_pos hq)).monotoneOn
    ⟨(wallArgument_mem a 0).1.le,(wallArgument_mem a 0).2⟩
    ⟨(wallArgument_mem b 0).1.le,(wallArgument_mem b 0).2⟩
  apply one_div_le_one_div_of_le (by positivity : 0<1+exp (2*(0-b)))
  have he : exp (2*(0-b)) ≤ exp (2*(0-a)) := exp_le_exp.mpr (by linarith only [hab])
  exact add_le_add_right he 1

theorem cavity_wall_lower {q c : ℝ} (hq : 1 ≤ q) (hc : 0 < c) :
    (sinh (π*q)/(π*q))*exp (-2/c^2)/(4*exp 1*q^2) ≤
      realProfile (q^2) (wallArgument (log (c*q)) 0) := by
  let L := sinh (π*q)/(π*q)
  have hq0 : 0 < q := by linarith
  have hq2 : 1 ≤ q^2 := by nlinarith
  have hL0 : 0 ≤ L := (div_pos (sinh_pos_iff.mpr (mul_pos pi_pos hq0)) (mul_pos pi_pos hq0)).le
  set n := ⌊q^2⌋₊
  have hn : (n:ℝ) ≤ q^2 := Nat.floor_le (sq_nonneg q)
  have hn' : q^2 ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hn1 : (0:ℝ)<(n:ℝ)+1 := by positivity
  let w := wallArgument (log (c*q)) 0
  have hw := wallArgument_mem (log (c*q)) 0
  have hfac : (1:ℝ)/2 ≤ q^2/(1+q^2) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hex : exp (q^2/((n:ℝ)+1)) ≤ exp 1 :=
    exp_le_exp.mpr ((div_le_one hn1).2 hn')
  have hlog : -(1/(c*q)^2) ≤ log w := by
    dsimp [w,wallArgument]
    rw [show 2*(0-log (c*q)) = -(log (c*q)+log (c*q)) by ring,
      exp_neg,exp_add,exp_log (mul_pos hc hq0),Real.log_div one_ne_zero (by positivity),log_one,zero_sub]
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+(c*q*(c*q))⁻¹)
    rw [pow_two,one_div]
    linarith
  have hpow : exp (-2/c^2) ≤ w^(n+1) := by
    rw [← exp_log (pow_pos hw.1 _), Real.log_pow, Real.exp_le_exp]
    push_cast
    calc
      -2/c^2 = -(2*q^2)/(c*q)^2 := by field_simp
      _ ≤ ((n:ℝ)+1)*(-(1/(c*q)^2)) := by
        rw [mul_neg, mul_one_div,neg_div,neg_le_neg_iff]
        gcongr
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hn1.le
  apply le_trans _ (profile_wall_lower_at hq0 (log (c*q)) n)
  change L*exp (-2/c^2)/(4*exp 1*q^2) ≤ q^2/(1+q^2) * (L/exp (q^2/((n:ℝ)+1))) * w^(n+1)/((n:ℝ)+1)
  calc
    _ = ((1:ℝ)/2*(L/exp 1)*exp (-2/c^2))/(2*q^2) := by ring
    _ ≤ ((1:ℝ)/2*(L/exp 1)*exp (-2/c^2))/((n:ℝ)+1) :=
      div_le_div_of_nonneg_left (by positivity) hn1 (by linarith)
    _ ≤ _ := by gcongr

theorem cavity_wall_log_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ => log (realProfile (q^2) (wallArgument (log (c*q)) 0))/(π*q))
      atTop (𝓝 1) := by
  let F := fun q : ℝ => realProfile (q^2) (wallArgument (q^2) 0)
  let G := fun q : ℝ => realProfile (q^2) (wallArgument (log (c*q)) 0)
  have hF : Tendsto (fun q : ℝ => log (F q)/(π*q)) atTop (𝓝 1) := polynomial_wall_log_limit
  let C := exp (-2/c^2)/(16*exp 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hscale : Tendsto (fun q : ℝ => π*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  have hconst : Tendsto (fun q : ℝ => log C/(π*q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hlog0 : Tendsto (fun q : ℝ => log q / q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlog : Tendsto (fun q : ℝ => 6*log q/(π*q)) atTop (𝓝 0) := by
    have h := hlog0.const_mul (6/π)
    simpa only [mul_zero] using h.congr (fun q => by ring)
  have hlo : Tendsto (fun q : ℝ => log (F q)/(π*q) + log C/(π*q)-6*log q/(π*q))
      atTop (𝓝 1) := by simpa using (hF.add hconst).sub hlog
  have bounds : ∀ᶠ q : ℝ in atTop,
      log (F q)/(π*q) + log C/(π*q)-6*log q/(π*q) ≤ log (G q)/(π*q) ∧
      log (G q)/(π*q) ≤ log (F q)/(π*q) := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop c] with q hq hqc
    have hq0 : 0 < q := by linarith
    have hFpos : 0 < F q := realProfile_pos (sq_nonneg q) _
    have hGpos : 0 < G q := realProfile_pos (sq_nonneg q) _
    have hBA : log (c*q) ≤ q^2 := (log_le_self (mul_nonneg hc.le hq0.le)).trans
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hqc) hq0.le])
    have hFP := (polynomial_wall_bounds hq).2
    have hGP := cavity_wall_lower hq hc
    have hcomp : F q*C/q^6 ≤ G q := by
      apply le_trans _ hGP
      calc
        _ ≤ (4*q^4*(sinh (π*q)/(π*q)))*C/q^6 := by gcongr
        _ = _ := by dsimp [C]; field_simp; ring
    have hl := Real.log_le_log (div_pos (mul_pos hFpos hC) (pow_pos hq0 _)) hcomp
    rw [Real.log_div (mul_pos hFpos hC).ne' (pow_ne_zero _ hq0.ne'),
      Real.log_mul hFpos.ne' hC.ne',Real.log_pow] at hl
    norm_num at hl
    constructor
    · rw [← add_div, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith : log (F q) + log C - 6*log q ≤ log (G q)) (mul_nonneg pi_pos.le hq0.le)
    · apply div_le_div_of_nonneg_right _ (mul_nonneg pi_pos.le hq0.le)
      exact log_le_log hGpos (wallProfile_mono hq0 hBA)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hF (bounds.mono fun q h => h.1) (bounds.mono fun q h => h.2)

end ABCFormal.PoschlSeries
