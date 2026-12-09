import ABCFormal.CrestWeight

/-! Polynomially weighted left large-deviation estimate for the positive
hypergeometric crest series. The peak has index n~q. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Real Set
open scoped Topology

theorem crest_weight_summable (q : ℝ) : Summable (crestWeight q) := by
  apply Complex.summable_ofReal.mp
  simpa [crestWeight,coeff_at_zero] using profile_summable (sq_nonneg q) (p:=0)
    (by norm_num) (w:=(1/2:ℂ)) (by norm_num)

theorem crest_le_total (q : ℝ) (n : ℕ) : crestWeight q n ≤ ∑' j, crestWeight q j :=
  (crest_weight_summable q).le_tsum n (fun j _ => crest_weight_nonneg q j)

theorem crest_total_pos (q : ℝ) : 0<∑' j, crestWeight q j := by
  have h := crest_le_total q 0
  simpa [crestWeight,realCoeff] using (zero_lt_one.trans_le (by simpa [crestWeight,realCoeff] using h) :
    (0:ℝ)<∑' j, crestWeight q j)

private theorem left_ratio {b : ℝ} (hb : 0<b) (hb1 : b<1) :
    ∃ a:ℝ, 1<a ∧ ∀ᶠ q : ℝ in atTop, ∀ n : ℕ, (n:ℝ)+1≤b*q →
      a*crestWeight q n ≤ crestWeight q (n+1) := by
  let a := (1/b^2 + 3)/4
  have hb2 : b^2<1 := by nlinarith [mul_pos hb (sub_pos.mpr hb1)]
  have hb2p : 0<b^2 := sq_pos_of_pos hb
  have hInv : 1<1/b^2 := (lt_div_iff₀ hb2p).2 (by linarith)
  have ha : 1<a := by dsimp [a]; linarith
  let c := 1-(2*a-1)*b^2
  have hce : c=(1-b^2)/2 := by dsimp [c,a]; field_simp; ring
  have hc : 0<c := by rw [hce]; linarith
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (1/c),eventually_gt_atTop (0:ℝ)] with q hq hqp
  intro n hn
  rw [crest_weight_succ,mul_comm a]
  apply mul_le_mul_of_nonneg_left _ (crest_weight_nonneg q n)
  rw [le_div_iff₀ (by positivity)]
  have h1 := pow_le_pow_left₀ (show (0:ℝ)≤n+1 by positivity) hn 2
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0≤2*a-1)
  have h3 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hq) hqp.le
  have h4 : (n:ℝ)+1≤q := hn.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hb1.le) hqp.le])
  dsimp [c] at h3
  nlinarith only [h2,h3,h4]

private theorem left_power {q b a : ℝ} (ha : 0≤a)
    (hr : ∀ n : ℕ, (n:ℝ)+1≤b*q → a*crestWeight q n ≤ crestWeight q (n+1))
    (n m : ℕ) (hn : ((n+m:ℕ):ℝ)≤b*q) :
    a^m*crestWeight q n ≤ crestWeight q (n+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : ((n+m:ℕ):ℝ)+1≤b*q := by simpa [Nat.cast_add,Nat.cast_succ,add_assoc] using hn
    have h := mul_le_mul_of_nonneg_left (ih (by linarith)) ha
    calc a^(m+1)*crestWeight q n = a*(a^m*crestWeight q n) := by ring
         _ ≤ _ := h
         _ ≤ _ := hr (n+m) hm

/-- Sum of the polynomially weighted weights below (1−ε)q. -/
theorem crest_lower_tail_bound {ε : ℝ} (hε : 0<ε) (h1 : ε<1) (k : ℕ) :
    ∃ A b : ℝ, 0<A ∧ 0<b ∧ b<1 ∧ ∀ᶠ q : ℝ in atTop,
      (∑ n ∈ Finset.range (⌊(1-ε)*q⌋₊+1), ((n:ℝ)+q+1)^k*crestWeight q n) ≤
      A*q^(k+1)*b^⌊ε*q/4⌋₊ * (∑' j, crestWeight q j) := by
  have hr1 : 0<1-ε/2 := by linarith
  obtain ⟨a,ha,hr⟩ := left_ratio hr1 (by linarith : 1-ε/2<1)
  have hap : 0<a := by linarith
  refine ⟨2*3^k,1/a,by positivity,by positivity,(div_lt_one hap).mpr ha,?_⟩
  filter_upwards [hr,eventually_ge_atTop (1:ℝ)] with q hq hQ
  let m := ⌊ε*q/4⌋₊
  let N := ⌊(1-ε)*q⌋₊
  let Z := ∑' j, crestWeight q j
  have hqp : 0<q := by linarith
  have hm : (m:ℝ)≤ε*q/4 := Nat.floor_le (by positivity)
  have hN : (N:ℝ)≤(1-ε)*q := Nat.floor_le (mul_nonneg (sub_nonneg.mpr h1.le) hqp.le)
  have hNq : (N:ℝ)≤q := by nlinarith [mul_nonneg hε.le hqp.le]
  have H (n : ℕ) (hn : n∈Finset.range (N+1)) :
      ((n:ℝ)+q+1)^k*crestWeight q n ≤ (3*q)^k*((1/a)^m*Z) := by
    have hn' : (n:ℝ)≤N := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
    have hn'' : ((n+m:ℕ):ℝ)≤(1-ε/2)*q := by push_cast; nlinarith [mul_nonneg hε.le hqp.le]
    have hh : a^m*crestWeight q n≤Z := (left_power hap.le hq n m hn'').trans (crest_le_total q _)
    have hw : crestWeight q n≤(1/a)^m*Z := by
      rw [one_div,inv_pow,← div_eq_inv_mul,le_div_iff₀ (pow_pos hap m)]
      simpa only [mul_comm (a^m) (crestWeight q n)] using hh
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k) hw
      (crest_weight_nonneg q n) (by positivity)
  have Hsum := Finset.sum_le_sum H
  calc _ ≤ (∑ _n ∈ Finset.range (N+1), (3*q)^k*((1/a)^m*Z)) := Hsum
       _ = ((N:ℝ)+1)*((3*q)^k*((1/a)^m*Z)) := by simp [nsmul_eq_mul]
       _ ≤ (2*q)*((3*q)^k*((1/a)^m*Z)) := by
         apply mul_le_mul_of_nonneg_right (by linarith)
         have hz : 0<Z := crest_total_pos q
         positivity
       _ = _ := by dsimp only [m,Z]; rw [mul_pow,pow_succ]; ring

end ABCFormal.PoschlSeries
