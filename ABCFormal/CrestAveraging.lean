import ABCFormal.CrestConcentration

/-! A concentrated positive crest series averages a polynomially bounded
complex kernel to its limit along q→∞, n/q→1. -/

noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set
open scoped Topology

def crestCenter : Filter (ℝ × ℕ) :=
  comap Prod.fst atTop ⊓ comap (fun s : ℝ × ℕ => (s.2:ℝ)/s.1) (𝓝 1)

instance : crestCenter.IsCountablyGenerated := by unfold crestCenter; infer_instance

theorem crestCenter_height : Tendsto (Prod.fst : ℝ × ℕ → ℝ) crestCenter atTop :=
  tendsto_comap.mono_left inf_le_left

theorem crestCenter_ratio : Tendsto (fun s : ℝ × ℕ => (s.2:ℝ)/s.1) crestCenter (𝓝 1) :=
  tendsto_comap.mono_left inf_le_right

theorem crestCenter_index : Tendsto (Prod.snd : ℝ × ℕ → ℕ) crestCenter atTop := by
  have h := Tendsto.pos_mul_atTop zero_lt_one crestCenter_ratio crestCenter_height
  apply tendsto_atTop.2
  intro n
  filter_upwards [h.eventually_ge_atTop (n:ℝ),crestCenter_height.eventually_gt_atTop 0] with s hs hq
  change (n:ℝ) ≤ (s.2:ℝ)/s.1*s.1 at hs
  rw [div_mul_cancel₀ _ (show s.1 ≠ 0 from ne_of_gt hq)] at hs
  exact_mod_cast hs

private theorem central_bound {K : ℝ → ℕ → ℂ} {A : ℂ}
    (hK : Tendsto (fun s : ℝ × ℕ => K s.1 s.2) crestCenter (𝓝 A)) {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ q : ℝ in atTop, ∀ n : ℕ, ¬crestOutside δ q n → ‖K q n-A‖ < e := by
  have h : {s : ℝ × ℕ | ‖K s.1 s.2-A‖ < e} ∈ crestCenter := by
    change ∀ᶠ s : ℝ × ℕ in crestCenter, ‖K s.1 s.2-A‖ < e
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.1 hK e he)
  unfold crestCenter at h
  obtain ⟨U,hU,T,hT,hsub⟩ := mem_inf_iff_superset.mp h
  obtain ⟨S,hS,hSU⟩ := mem_comap.mp hU
  obtain ⟨J,hJ,hJT⟩ := mem_comap.mp hT
  obtain ⟨r,hr,hrJ⟩ := Metric.mem_nhds_iff.mp hJ
  let δ := min r (1/2)
  have hδ : 0<δ := lt_min hr (by norm_num)
  refine ⟨δ,hδ,(min_le_right ..).trans_lt (by norm_num : (1/2:ℝ)<1),?_⟩
  filter_upwards [hS,eventually_gt_atTop (0:ℝ)] with q hq hpos
  intro n hn
  have hn' := not_or.mp hn
  have hl : 1-δ < (n:ℝ)/q := (lt_div_iff₀ hpos).mpr (lt_of_not_ge hn'.1)
  have hh : (n:ℝ)/q < 1+δ := (div_lt_iff₀ hpos).mpr (lt_of_not_ge hn'.2)
  have hd : (n:ℝ)/q ∈ Metric.ball 1 r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have hdR := min_le_left r (1/2:ℝ)
    change δ ≤ r at hdR
    constructor <;> linarith
  exact hsub (a:=(q,n)) ⟨hSU (a:=(q,n)) hq,hJT (a:=(q,n)) (hrJ hd)⟩

def crestAverage (K : ℝ → ℕ → ℂ) (q : ℝ) :=
  (∑' n : ℕ, (crestWeight q n:ℂ)*K q n)/((∑' n, crestWeight q n : ℝ):ℂ)

theorem crest_average_of_concentration {K : ℝ → ℕ → ℂ} {A : ℂ} {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hpoly : ∀ᶠ q : ℝ in atTop, ∀ n : ℕ, ‖K q n‖ ≤ C*((n:ℝ)+q+1)^k)
    (hcenter : Tendsto (fun s : ℝ × ℕ => K s.1 s.2) crestCenter (𝓝 A)) :
    Tendsto (crestAverage K) atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.2
  intro e he
  obtain ⟨δ,hδ,hδ1,hclose⟩ := central_bound hcenter (half_pos he)
  let H := C+‖A‖
  have hH : 0 ≤ H := add_nonneg hC (norm_nonneg _)
  let T := fun q : ℝ => fun n : ℕ => if crestOutside δ q n then ((n:ℝ)+q+1)^k*crestWeight q n else 0
  have hsmall : ∀ᶠ q : ℝ in atTop, H*((∑' n, T q n)/(∑' n, crestWeight q n)) < e/2 := by
    have hh := (crest_tails_decay hδ hδ1 k).const_mul H
    rw [mul_zero] at hh
    exact hh.eventually_lt_const (half_pos he)
  filter_upwards [hpoly,hclose,hsmall,eventually_ge_atTop (1:ℝ)] with q hk hc ht hq
  let W := crestWeight q
  let Z := ∑' n, W n
  let P := fun n : ℕ => ((n:ℝ)+q+1)^k
  have hZ : 0 < Z := crest_total_pos q
  have hW := crest_weight_summable q
  have hP := crest_polynomial_summable (zero_le_one.trans hq) k
  have hP1 (n : ℕ) : 1 ≤ P n := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hT : Summable (T q) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hP
    · dsimp [T]; split_ifs <;> first | exact mul_nonneg (le_trans zero_le_one (hP1 n)) (crest_weight_nonneg _ _) | exact le_rfl
    · dsimp [T]; split_ifs <;> first | exact le_rfl | exact mul_nonneg (le_trans zero_le_one (hP1 n)) (crest_weight_nonneg _ _)
  have hmaj := (hW.mul_left (e/2)).add (hT.mul_left H)
  have hterm (n : ℕ) : ‖(W n:ℂ)*(K q n-A)‖ ≤ (e/2)*W n + H*T q n := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (crest_weight_nonneg _ _)]
    by_cases ho : crestOutside δ q n
    · have hm : ‖K q n-A‖ ≤ H*P n := (norm_sub_le _ _).trans (calc
          ‖K q n‖+‖A‖ ≤ C*P n+‖A‖*P n := add_le_add (hk n)
            (le_mul_of_one_le_right (norm_nonneg _) (hP1 n))
          _ = _ := by dsimp [H]; ring)
      simp only [T,ite_eq_left ho]
      exact (mul_le_mul_of_nonneg_left hm (crest_weight_nonneg _ _)).trans (by
        dsimp [P,W]; nlinarith [mul_nonneg (half_pos he).le (crest_weight_nonneg q n)])
    · simp only [T,ite_eq_right ho,mul_zero,add_zero]
      rw [mul_comm (e/2)]
      exact mul_le_mul_of_nonneg_left (hc n ho).le (crest_weight_nonneg _ _)
  have hsn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hmaj
  have hs := hsn.of_norm
  have ha : Summable (fun n : ℕ => (W n:ℂ)*A) := (Complex.summable_ofReal.mpr hW).mul_right A
  have hK : Summable (fun n : ℕ => (W n:ℂ)*K q n) := (hs.add ha).congr (fun n => by ring)
  have hdiff : (∑' n, (W n:ℂ)*(K q n-A)) = (∑' n, (W n:ℂ)*K q n)-(Z:ℂ)*A := by
    simp only [mul_sub,hK.tsum_sub ha,tsum_mul_right,← Complex.ofReal_tsum,Z]
  have hbound := (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm hmaj)
  rw [(hW.mul_left (e/2)).tsum_add (hT.mul_left H),tsum_mul_left,tsum_mul_left] at hbound
  have hdiff' : crestAverage K q - A = (∑' n, (W n:ℂ)*(K q n-A))/(Z:ℂ) := by
    rw [hdiff]
    change _/(Z:ℂ)-A=(_-(Z:ℂ)*A)/(Z:ℂ)
    field_simp [Complex.ofReal_ne_zero.mpr hZ.ne']
    rfl
  rw [dist_eq_norm,hdiff',norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hZ]
  apply (div_lt_iff₀ hZ).2
  apply hbound.trans_lt
  change (e/2)*Z + H*(∑' n, T q n) < e*Z
  have hh : H*(∑' n, T q n) < (e/2)*Z := (div_lt_iff₀ hZ).1 (by simpa [mul_div_assoc] using ht)
  linarith

end ABCFormal.PoschlSeries
