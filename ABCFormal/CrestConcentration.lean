import ABCFormal.CrestIndicators
import ABCFormal.CrestRightTail

/-! Polynomially weighted concentration of the positive crest coefficients.
All energies, momenta, and indices here are dimensionless. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Real
open scoped Topology

theorem crest_polynomial_summable {q : ℝ} (hq : 0≤q) (k : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ)+q+1)^k*crestWeight q n) := by
  obtain ⟨M,hM⟩ := major_bounded (sq_nonneg q)
  have hM' (n : ℕ) : realCoeff (q^2) n≤M := by
    have h := (coeff_bound (sq_nonneg q) (p:=0) (by norm_num) n).trans (hM n)
    simpa [coeff_at_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (realCoeff_nonneg (sq_nonneg q) _)] using h
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) k (r:=1/2) (by norm_num)).comp_injective
    (show Function.Injective (fun n:ℕ => n+1) from Nat.succ_injective)
  have h2 : Summable (fun n : ℕ => (((n:ℝ)+1)^k*(1/2:ℝ)^n)*((q+1)^k*M)) := by
    have H := (h1.mul_left 2).mul_right ((q+1)^k*M)
    convert H using 1
    funext n
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ (1/2:ℝ)]
    ring
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (crest_weight_nonneg q n)) _ h2
  intro n
  have hP := pow_le_pow_left₀ (show 0≤(n:ℝ)+q+1 by positivity)
    (show (n:ℝ)+q+1≤((n:ℝ)+1)*(q+1) by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hq]) k
  have hC := mul_le_mul_of_nonneg_right (hM' n) (pow_nonneg (by norm_num : (0:ℝ)≤1/2) n)
  exact (mul_le_mul hP hC (crest_weight_nonneg q n) (by positivity)).trans_eq (by rw [mul_pow]; ring)

private theorem floor_geometric_decay {b ε : ℝ} (hb : 0<b) (hb1 : b<1) (he : 0<ε) (k : ℕ) :
    Tendsto (fun q : ℝ => q^k*b^⌊ε*q/4⌋₊) atTop (𝓝 0) := by
  let c := -(log b)*ε/4
  have hl := Real.log_neg hb hb1
  have hc : 0<c := div_pos (mul_pos (neg_pos.mpr hl) he) (by norm_num)
  have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop hc)
  have H' : Tendsto (fun q : ℝ => q^k*(exp (-(c*q))*exp (-log b))) atTop (𝓝 0) := by
    have hlim := (H.div_const (c^k)).mul_const (exp (-log b))
    simpa only [zero_div,zero_mul] using (hlim.congr (fun q => by
      dsimp only [Function.comp_apply,id_eq]
      rw [mul_pow]
      field_simp [hc.ne']))
  apply squeeze_zero' _ _ H'
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq using mul_nonneg (pow_nonneg hq _) (pow_nonneg hb.le _)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
    rw [← Real.exp_add, ← Real.exp_log (pow_pos hb _),Real.log_pow]
    apply Real.exp_le_exp.mpr
    have h := Nat.lt_floor_add_one (ε*q/4)
    dsimp [c]
    nlinarith [mul_le_mul_of_nonpos_right (show ε*q/4-1≤(⌊ε*q/4⌋₊:ℝ) by linarith) hl.le]

private theorem tail_split {ε q : ℝ} (he : 0<ε) (he1 : ε<1) (hq : 0<q) (k : ℕ) :
    (∑' n : ℕ, if crestOutside ε q n then ((n:ℝ)+q+1)^k*crestWeight q n else 0) ≤
      (∑ n ∈ Finset.range (⌊(1-ε)*q⌋₊+1), ((n:ℝ)+q+1)^k*crestWeight q n) +
      (∑' j : ℕ, (((⌈(1+ε)*q⌉₊+j:ℕ):ℝ)+q+1)^k*crestWeight q (⌈(1+ε)*q⌉₊+j)) := by
  classical
  let f := fun n : ℕ => ((n:ℝ)+q+1)^k*crestWeight q n
  let lo := Finset.range (⌊(1-ε)*q⌋₊+1)
  let hi := ⌈(1+ε)*q⌉₊
  have hfi := crest_polynomial_summable hq.le k
  have p (n : ℕ) : 0≤f n := mul_nonneg (by positivity) (crest_weight_nonneg q _)
  have hmem (n : ℕ) : n∈lo ↔ (n:ℝ)≤(1-ε)*q := by
    rw [show (n∈lo) ↔ n≤⌊(1-ε)*q⌋₊ by simp only [lo,Finset.mem_range,Nat.lt_succ_iff]]
    exact Nat.le_floor_iff (mul_nonneg (sub_nonneg.mpr he1.le) hq.le)
  have hhi (n : ℕ) : hi≤n ↔ (1+ε)*q≤(n:ℝ) := Nat.ceil_le
  let low := fun n : ℕ => if n ∈ lo then f n else 0
  let high := fun n : ℕ => if hi≤n then f n else 0
  have hlow : ∑' n, low n = ∑ n ∈ lo, f n := by
    rw [tsum_eq_sum (s:=lo) (fun n hn => by simp [low, hn])]
    apply Finset.sum_congr rfl
    intro n hn; simp [low,hn]
  have hsum : Summable high := Summable.of_nonneg_of_le
    (fun n => by dsimp [high]; split <;> first | exact p n | exact le_rfl)
    (fun n => by dsimp [high]; split <;> first | exact p n | exact le_rfl) hfi
  have high_eq : ∑' n, high n = ∑' j, f (hi+j) := by
    rw [← hsum.sum_add_tsum_nat_add hi]
    have z : ∑ n ∈ Finset.range hi, high n = 0 := Finset.sum_eq_zero (fun n hn => by
      simp [high,not_le.mpr (Finset.mem_range.mp hn)])
    rw [z,zero_add]
    exact tsum_congr (fun j => by simp [high,Nat.add_comm])
  let F := fun n : ℕ => if crestOutside ε q n then f n else 0
  have eq : F = fun n => low n+high n := by
    funext n
    have H : ¬((n:ℝ)≤(1-ε)*q ∧ (1+ε)*q≤(n:ℝ)) := by rintro ⟨h,t⟩; nlinarith [mul_pos he hq]
    by_cases hl : n∈lo
    · have hL := (hmem n).1 hl
      have hh : ¬ hi≤n := fun t => H ⟨hL,(hhi n).1 t⟩
      simp [F,low,high,crestOutside,hl,hh,hL]
    · have hL := mt (hmem n).2 hl
      by_cases hh : hi≤n
      · simp [F,low,high,crestOutside,hl,hh,(hhi n).1 hh]
      · simp [F,low,high,crestOutside,hl,hh,hL,mt (hhi n).2 hh]
  change (∑' n, F n) ≤ (∑ n ∈ lo, f n) + ∑' j, f (hi+j)
  have hls : Summable low := summable_of_ne_finset_zero (s:=lo) (fun n hn => by simp [low,hn])
  rw [eq,hls.tsum_add hsum,hlow,high_eq]

theorem crest_tails_decay {ε : ℝ} (hε : 0<ε) (h1 : ε<1) (k : ℕ) :
    Tendsto (fun q : ℝ => (∑' n : ℕ, if crestOutside ε q n then
      ((n:ℝ)+q+1)^k*crestWeight q n else 0)/(∑' n : ℕ, crestWeight q n)) atTop (𝓝 0) := by
  obtain ⟨A,b,hA,hb,hb1,hl⟩ := crest_lower_tail_bound hε h1 k
  obtain ⟨C,d,hC,hd,hd1,hu⟩ := crest_upper_tail_bound hε h1 k
  have H := ((floor_geometric_decay hb hb1 hε (k+1)).const_mul A).add
    ((floor_geometric_decay hd hd1 hε k).const_mul C)
  simp only [mul_zero,add_zero] at H
  apply squeeze_zero' _ _ H
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    apply div_nonneg _ (crest_total_pos q).le
    apply tsum_nonneg
    intro n; split <;> first | exact mul_nonneg (by positivity) (crest_weight_nonneg q n) | rfl
  · filter_upwards [hl,hu,eventually_gt_atTop (0:ℝ)] with q hlo hhi hq
    rw [div_le_iff₀ (crest_total_pos q)]
    exact ((tail_split hε h1 hq k).trans (add_le_add hlo hhi)).trans_eq (by ring)
end ABCFormal.PoschlSeries
