import ABCFormal.CrestWeight

/-! Exponentially small upper tail of the positive crest weights. A gap
between a geometric comparison index and the start of the tail retains
exponential decay after multiplication by any fixed power of the index. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set
open scoped Topology

private theorem weight_le_total (q : ℝ) (n : ℕ) : crestWeight q n≤∑' j,crestWeight q j := by
  have H : Summable (crestWeight q) := by
    apply Complex.summable_ofReal.mp
    simpa [crestWeight,coeff_at_zero] using
      profile_summable (sq_nonneg q) (p:=0) (w:= (1/2:ℂ)) (by norm_num) (by norm_num)
  exact H.le_tsum n (fun j _ => crest_weight_nonneg q j)

private theorem ratio_upper {q ε : ℝ} (hq : 0≤q) (he : 0<ε) (hl : ε<1)
    (n : ℕ) (hn : (1+ε/2)*q≤n) :
    crestWeight q (n+1) ≤ (1-ε/8)*crestWeight q n := by
  have hεq : 0≤ε*q := mul_nonneg he.le hq
  have hq' : q≤(n:ℝ)+1 := by linarith
  have hm : 1≤(1-ε/4)*(1+ε/2) := by nlinarith [mul_pos he (show 0<2-ε by linarith)]
  have hco : 0≤1-ε/4 := by linarith
  have hu : q≤(1-ε/4)*((n:ℝ)+1) := by
    nlinarith only [mul_le_mul_of_nonneg_right hm hq,
      mul_le_mul_of_nonneg_left hn hco,hco]
  have hs := mul_le_mul hu hq' hq (mul_nonneg hco (by positivity : 0≤(n:ℝ)+1))
  rw [crest_weight_succ,mul_comm (1-ε/8)]
  apply mul_le_mul_of_nonneg_left _ (crest_weight_nonneg q n)
  apply (div_le_iff₀ (by positivity : 0<2*((n:ℝ)+1)^2)).mpr
  nlinarith only [hs, Nat.cast_nonneg (α:=ℝ) n]

private theorem weighted_geom {b : ℝ} (hb : 0<b) (hb' : b<1) (k : ℕ) :
    Summable (fun j:ℕ => ((j:ℝ)+1)^k*b^j) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k (r:=b)
    (by rw [Real.norm_eq_abs,abs_of_pos hb]; exact hb')
  have H := (h.comp_injective (Nat.succ_injective)).mul_right (1/b)
  apply H.congr
  intro n
  simp only [Function.comp_apply,Nat.cast_succ,pow_succ]
  field_simp [hb.ne']

theorem crest_upper_tail_bound {ε : ℝ} (he : 0<ε) (hl : ε<1) (k : ℕ) :
    ∃ A b : ℝ, 0<A ∧ 0<b ∧ b<1 ∧ ∀ᶠ q : ℝ in atTop,
      (∑' j : ℕ, (((⌈(1+ε)*q⌉₊+j : ℕ):ℝ)+q+1)^k * crestWeight q (⌈(1+ε)*q⌉₊+j)) ≤
        A*q^k*b^⌊ε*q/4⌋₊ * (∑' n : ℕ, crestWeight q n) := by
  let b := 1-ε/8
  have hb : 0<b := by dsimp [b]; linarith
  have hb' : b<1 := by dsimp [b]; linarith
  let f := fun j:ℕ => ((j:ℝ)+1)^k*b^j
  have hf : Summable f := weighted_geom hb hb' k
  have hf0 (j : ℕ) : 0≤f j := by dsimp [f]; positivity
  have hsum : 0 < ∑' j, f j := (by simp [f] : 0<f 0).trans_le (hf.le_tsum 0 (fun j _ => hf0 j))
  refine ⟨5^k*(∑' j,f j),b,by positivity,hb,hb',?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq
  let N := ⌈(1+ε)*q⌉₊
  let m := ⌊ε*q/4⌋₊
  let i := N-m
  let Z := ∑' n, crestWeight q n
  have hZ : 0≤Z := tsum_nonneg (crest_weight_nonneg q)
  have hq0 : 0≤q := by linarith
  have hN : (1+ε)*q ≤ (N:ℝ) := Nat.le_ceil _
  have hM : (m:ℝ) ≤ ε*q/4 := Nat.floor_le (by positivity)
  have hmN : m ≤ N := by exact_mod_cast (by nlinarith [mul_nonneg he.le hq0] : (m:ℝ)≤N)
  have hi : i+m=N := Nat.sub_add_cancel hmN
  have hi' : (1+ε/2)*q≤(i:ℝ) := by
    have hh : (i:ℝ)+m=N := by exact_mod_cast hi
    nlinarith only [hh,hN,hM,mul_nonneg he.le hq0]
  have grow (n : ℕ) : crestWeight q (i+n) ≤ b^n * crestWeight q i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := ratio_upper hq0 he hl (i+n) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
      refine hh.trans ((mul_le_mul_of_nonneg_left ih hb.le).trans_eq ?_)
      dsimp [b]
      rw [pow_succ]
      ring
  have hN' : (N:ℝ)≤2*q+1 := by
    have hsmall := Nat.ceil_lt_add_one (show 0≤(1+ε)*q by positivity)
    nlinarith only [hsmall,mul_le_mul_of_nonneg_right hl.le hq0]
  let C := 5^k*q^k*b^m*Z
  have hC : 0≤C := by dsimp [C]; positivity
  have hterm (j:ℕ) : (((N+j:ℕ):ℝ)+q+1)^k*crestWeight q (N+j) ≤ C*f j := by
    have hj : 0≤(j:ℝ) := Nat.cast_nonneg j
    have hpoly : (((N+j:ℕ):ℝ)+q+1)^k ≤ (5*q*((j:ℝ)+1))^k := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      nlinarith only [hN',hq,mul_le_mul_of_nonneg_right hq hj,hj]
    have hw : crestWeight q (N+j) ≤ b^(m+j)*Z := by
      have H := grow (m+j)
      rw [← Nat.add_assoc,hi] at H
      exact H.trans (mul_le_mul_of_nonneg_left (weight_le_total q i) (pow_nonneg hb.le _))
    refine (mul_le_mul hpoly hw (crest_weight_nonneg q (N+j)) (by positivity)).trans_eq ?_
    dsimp [C,f]
    rw [pow_add,mul_pow,mul_pow]
    ring
  have hComparison := hf.mul_left C
  have hseries : Summable (fun j:ℕ => (((N+j:ℕ):ℝ)+q+1)^k*crestWeight q (N+j)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (crest_weight_nonneg q _)) hterm hComparison
  have H := hseries.tsum_le_tsum hterm hComparison
  rw [tsum_mul_left] at H
  apply H.trans_eq
  dsimp [C,N,m,Z]
  ring

end ABCFormal.PoschlSeries
