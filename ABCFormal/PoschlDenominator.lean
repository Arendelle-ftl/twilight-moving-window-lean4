import ABCFormal.PoschlProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Exponential growth of the exact Pöschl–Teller threshold denominator. -/
noncomputable section
open Filter Real Set
open scoped Topology
namespace ABCFormal.PoschlSeries

theorem eulerProduct_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (eulerProduct q) atTop (𝓝 (sinh (π*q)/(π*q))) := by
  have h := (Complex.continuous_im.tendsto _).comp
    (Complex.tendsto_euler_sin_prod ((q:ℂ)*Complex.I))
  have hr (n : ℕ) : ∏ j ∈ Finset.range n, (1 - ((q:ℂ)*Complex.I)^2/((j:ℂ)+1)^2)
       = (eulerProduct q n : ℂ) := by
    rw [eulerProduct, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro j hj
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  have hπ : (π:ℂ)*((q:ℂ)*Complex.I) = ((π*q:ℝ):ℂ)*Complex.I := by push_cast; ring
  simp only [Function.comp_def, hπ, hr, Complex.sin_mul_I, ← Complex.ofReal_sinh,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, mul_zero, zero_add, mul_one, add_zero, sub_zero] at h
  have h' := h.div_const (π*q)
  refine h'.congr (fun n => ?_)
  field_simp
  
theorem profile_wall_upper {q : ℝ} (hq : 0 < q) (B : ℝ) :
    realProfile (q^2) (wallArgument B 0) ≤
      1+q^2*(sinh (π*q)/(π*q))*(log (1+exp (2*B))) := by
  set w := wallArgument B 0
  have hm := wallArgument_mem B 0
  have hb := (realProfile_upper (q:=q) hm.1.le hm.2
    (fun n => (eulerProduct_mono q).ge_of_tendsto (eulerProduct_tendsto hq) n))
  have hw : 1-wallArgument B 0 = (1+exp (2*B))⁻¹ := by
    unfold wallArgument
    rw [show 2*(0-B)= -(2*B) by ring, exp_neg]
    field_simp
    ring
  simpa only [hw, Real.log_inv, neg_neg] using hb

theorem profile_wall_lower_at {q : ℝ} (hq : 0 < q) (B : ℝ) (n : ℕ) :
    q^2/(1+q^2) * ((sinh (π*q)/(π*q)) / exp (q^2/((n:ℝ)+1))) *
        (wallArgument B 0)^(n+1)/((n:ℝ)+1)
      ≤ realProfile (q^2) (wallArgument B 0) := by
  let k := n+1
  have hk : 0 < k := Nat.succ_pos _
  have ht := (eulerProduct_tendsto hq).comp (tendsto_add_atTop_nat k)
  have hp : sinh (π*q)/(π*q) ≤ eulerProduct q k * exp (q^2/(k:ℝ)) := by
    apply le_of_tendsto ht
    filter_upwards with s
    change eulerProduct q (s+k) ≤ _
    rw [Nat.add_comm]
    apply (eulerProduct_tail q hk s).trans
    apply mul_le_mul_of_nonneg_left _ (eulerProduct_nonneg _ _)
    apply Real.exp_le_exp.mpr
    exact sub_le_self _ (by positivity)
  have hp' := (div_le_iff₀ (exp_pos _)).mpr hp
  have hw := wallArgument_mem B 0
  have ha := (mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ q^2/(1+q^2))).trans
    (scaledCoeff_bounds q n).1
  have hs := realProfile_summable (q:=q) hw.1.le hw.2
  apply le_trans _ (hs.le_tsum (n+1) (fun j _ => mul_nonneg (realCoeff_nonneg (sq_nonneg q) _) (pow_nonneg hw.1.le _)))
  apply (div_le_iff₀ (by positivity)).mpr
  convert (mul_le_mul_of_nonneg_right ha (pow_nonneg hw.1.le (n+1))) using 1
  · dsimp [k]; push_cast; ring
  · ring

theorem wall_defect (B : ℝ) : 1-wallArgument B 0 = 1/(1+exp (2*B)) := by
  unfold wallArgument
  rw [show 2*(0-B)= -(2*B) by ring, exp_neg]
  field_simp
  ring

/-- Two-sided wall bounds along the explicit increasing-cavity path B=q². -/
theorem polynomial_wall_bounds {q : ℝ} (hq : 1 ≤ q) :
    (sinh (π*q)/(π*q)) / (8*exp 1*q^2) ≤ realProfile (q^2) (wallArgument (q^2) 0) ∧
    realProfile (q^2) (wallArgument (q^2) 0) ≤ 4*q^4*(sinh (π*q)/(π*q)) := by
  let L := sinh (π*q)/(π*q)
  have hq0 : 0 < q := by linarith
  have hq2 : 1 ≤ q^2 := by nlinarith
  have hL : 1 ≤ L := by
    simpa [eulerProduct, L] using (eulerProduct_mono q).ge_of_tendsto (eulerProduct_tendsto hq0) 0
  have hL0 : 0 ≤ L := by linarith
  set n := ⌊q^2⌋₊
  have hn : (n:ℝ) ≤ q^2 := Nat.floor_le (sq_nonneg q)
  have hn' : q^2 ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hn1 : (0:ℝ)<(n:ℝ)+1 := by positivity
  let w := wallArgument (q^2) 0
  have hw := wallArgument_mem (q^2) 0
  have hfac : (1:ℝ)/2 ≤ q^2/(1+q^2) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hex : exp (q^2/((n:ℝ)+1)) ≤ exp 1 :=
    exp_le_exp.mpr ((div_le_one hn1).2 hn')
  have hdef : ((n:ℝ)+1)*(1-w) ≤ 1/2 := by
    dsimp [w]
    rw [wall_defect, mul_one_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith [Real.add_one_le_exp (2*q^2)]
  have hpow : (1:ℝ)/2 ≤ w^(n+1) := by
    have h := one_add_mul_sub_le_pow (a:=w) (by dsimp [w]; linarith [hw.1] : -1 ≤ w) (n+1)
    push_cast at h
    linarith
  constructor
  · apply le_trans _ (profile_wall_lower_at hq0 (q^2) n)
    change L/(8*exp 1*q^2) ≤ q^2/(1+q^2) * (L/exp (q^2/((n:ℝ)+1))) * w^(n+1)/((n:ℝ)+1)
    calc
      L / (8*exp 1*q^2) = ((1:ℝ)/2*(L/exp 1)*(1/2))/(2*q^2) := by ring
      _ ≤ ((1:ℝ)/2*(L/exp 1)*(1/2))/((n:ℝ)+1) :=
        div_le_div_of_nonneg_left (by positivity) hn1 (by linarith)
      _ ≤ _ := by gcongr
  · apply (profile_wall_upper hq0 (q^2)).trans
    have hx : 1 ≤ exp (2*q^2) := one_le_exp (by positivity)
    have hlog : log (1+exp (2*q^2)) ≤ 3*q^2 := by
      calc
        _ ≤ log (2*exp (2*q^2)) := log_le_log (by positivity) (by linarith)
        _ = log 2 + 2*q^2 := by rw [Real.log_mul (by norm_num) (exp_ne_zero _), log_exp]
        _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    change 1 + q^2*L*log (1+exp (2*q^2)) ≤ 4*q^4*L
    have hq4 : 1 ≤ q^4 := by nlinarith [mul_self_le_mul_self zero_le_one hq2]
    have hLq := mul_le_mul hq4 hL (by norm_num : (0:ℝ)≤1) (by positivity : 0≤q^4)
    nlinarith [mul_le_mul_of_nonneg_left hlog (mul_nonneg (sq_nonneg q) hL0)]

/-- The exponent is derived from the exact convergent Gauss series; no WKB
matching or assumed threshold-prefactor law enters this result. -/
theorem polynomial_wall_log_limit :
    Tendsto (fun q : ℝ => log (realProfile (q^2) (wallArgument (q^2) 0))/(π*q))
      atTop (𝓝 1) := by
  have hscale : Tendsto (fun q : ℝ => π*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  have hc (c : ℝ) : Tendsto (fun q : ℝ => c/(π*q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hlog0 : Tendsto (fun q : ℝ => log q / q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlog (c : ℝ) : Tendsto (fun q : ℝ => c*log q/(π*q)) atTop (𝓝 0) := by
    have h := hlog0.const_mul (c/π)
    simpa only [mul_zero] using h.congr (fun q => by ring)
  let cl := log 4 + log π + log 8 + 1
  let cu := log 4 - log π
  have lo : Tendsto (fun q : ℝ => 1-cl/(π*q)-3*log q/(π*q)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (hc cl)).sub (hlog 3)
  have hi : Tendsto (fun q : ℝ => 1+cu/(π*q)+3*log q/(π*q)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add (hc cu)).add (hlog 3)
  have hb : ∀ᶠ q : ℝ in atTop,
      1-cl/(π*q)-3*log q/(π*q) ≤ log (realProfile (q^2) (wallArgument (q^2) 0))/(π*q) ∧
      log (realProfile (q^2) (wallArgument (q^2) 0))/(π*q) ≤ 1+cu/(π*q)+3*log q/(π*q) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq
    have hq0 : 0 < q := by linarith
    have hx : 0 < π*q := mul_pos pi_pos hq0
    have hx1 : 1 ≤ π*q := by nlinarith [Real.two_le_pi, mul_nonneg (sub_nonneg.mpr hq) Real.pi_pos.le]
    have hS := sinh_pos_iff.mpr hx
    have hSL : exp (π*q)/4 ≤ sinh (π*q) := by
      rw [sinh_eq]
      have he := Real.exp_le_one_iff.mpr (show -(π*q) ≤ 0 by linarith)
      linarith [Real.add_one_le_exp (π*q)]
    have hSU : sinh (π*q) ≤ exp (π*q) := by rw [sinh_eq]; linarith [exp_pos (-(π*q)), exp_pos (π*q)]
    have hlogSL := Real.log_le_log (show 0 < exp (π*q)/4 by positivity) hSL
    have hlogSU := Real.log_le_log hS hSU
    rw [Real.log_div (exp_ne_zero _) (by norm_num),log_exp] at hlogSL
    rw [log_exp] at hlogSU
    obtain ⟨a,b⟩ := polynomial_wall_bounds hq
    have hF : 0 < realProfile (q^2) (wallArgument (q^2) 0) :=
      lt_of_lt_of_le (by positivity) a
    have ha := Real.log_le_log (show 0 < (sinh (π*q)/(π*q))/(8*exp 1*q^2) by positivity) a
    have hb := Real.log_le_log hF b
    rw [Real.log_div (div_pos hS hx).ne' (by positivity),Real.log_div hS.ne' hx.ne',
      Real.log_mul Real.pi_pos.ne' hq0.ne',Real.log_mul (by positivity) (pow_ne_zero _ hq0.ne'),
      Real.log_mul (by norm_num) (exp_ne_zero _),log_exp,Real.log_pow] at ha
    rw [Real.log_mul (by positivity) (div_pos hS hx).ne',Real.log_div hS.ne' hx.ne',
      Real.log_mul Real.pi_pos.ne' hq0.ne',Real.log_mul (by norm_num) (pow_ne_zero _ hq0.ne'),
      Real.log_pow] at hb
    norm_num at ha hb
    dsimp [cl,cu]
    constructor
    · rw [le_div_iff₀ hx, sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hx.ne']
      linarith
    · rw [div_le_iff₀ hx, add_mul, add_mul, div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hx.ne']
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (hb.mono fun q h => h.1) (hb.mono fun q h => h.2)

end ABCFormal.PoschlSeries
