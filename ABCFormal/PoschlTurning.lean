import ABCFormal.PoschlCapCut

/-! The left classical turning point of the capped positive eigenfunction
stays a nonzero and bounded distance from the Dirichlet wall. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries
open ABCFormal.PoschlTeller

private theorem affine_bound {f df : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (df x) x) (hb : ∀ x ∈ Ico a b, df x ≤ M) :
    f b ≤ f a+M*(b-a) := by
  exact image_le_of_deriv_right_le_deriv_boundary (f:=f) (f':=df)
    (B:=fun x => f a+M*(x-a)) (B':=fun _=>M) (a:=a) (b:=b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => (hd x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
    (by simp) (by fun_prop) (fun x _ => by
      simpa only [id_eq, mul_one] using ((((hasDerivAt_id x).sub_const a).const_mul M).const_add (f a)).hasDerivWithinAt)
    hb (right_mem_Icc.mpr hab)

/-- At the right edge of an allowed interval, a nontrivial positive mode
with a decreasing cap tail forces E R² ≥ 1. -/
theorem turning_width_bound {ψ dψ V : ℝ → ℝ} {t B eig E : ℝ}
    (ht : 0 ≤ t) (htB : t ≤ B) (hE : 0 < eig) (hEM : eig ≤ E)
    (hψ0 : ψ 0 = 0) (hψ : ∀ x, 0 ≤ x → 0 ≤ ψ x) (hV : ∀ x, 0 ≤ x → 0 ≤ V x)
    (hd : ∀ x, 0 ≤ x → HasDerivAt ψ (dψ x) x)
    (hdd : ∀ x ∈ Icc 0 B, HasDerivAt dψ ((V x-eig)*ψ x) x)
    (hallow : ∀ x ∈ Ico 0 t, V x ≤ eig) (hforb : ∀ x ∈ Icc t B, eig ≤ V x)
    (htail : dψ B ≤ 0) (hnonzero : ∃ x ∈ Icc 0 B, 0 < ψ x) : 1 ≤ E*t^2 := by
  let s := dψ 0
  have hder (x : ℝ) (hx : x ∈ Icc 0 t) : dψ x ≤ s := by
    apply le_trans (affine_bound (f:=dψ) (M:=0) hx.1
      (fun y hy => hdd y ⟨hy.1, (hy.2.trans hx.2).trans htB⟩)
      (fun y hy => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hallow y ⟨hy.1,hy.2.trans_le hx.2⟩)) (hψ y hy.1)))
    simp [s]
  have hdec (x : ℝ) (hx : x ∈ Icc t B) : dψ x ≤ 0 := by
    have h := affine_bound (f:=fun y => -dψ y) (M:=0) hx.2
      (fun y hy => (hdd y ⟨(ht.trans hx.1).trans hy.1,hy.2⟩).neg)
      (fun y hy => neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr (hforb y ⟨hx.1.trans hy.1,hy.2.le⟩))
        (hψ y ((ht.trans hx.1).trans hy.1))))
    linarith
  have hs : 0 < s := by
    by_contra! hno
    obtain ⟨x,hx,hpos⟩ := hnonzero
    have h := affine_bound (f:=ψ) (M:=0) hx.1 (fun y hy => hd y hy.1) (fun y hy => by
      by_cases hy' : y ≤ t
      · exact (hder y ⟨hy.1,hy'⟩).trans hno
      · exact hdec y ⟨(le_of_not_ge hy'),hy.2.le.trans hx.2⟩)
    simp [hψ0] at h
    linarith
  have hus (x : ℝ) (hx : x ∈ Icc 0 t) : ψ x ≤ s*t := by
    have hp := affine_bound (f:=ψ) hx.1 (fun y hy => hd y hy.1)
      (fun y hy => hder y ⟨hy.1,hy.2.le.trans hx.2⟩)
    simpa only [hψ0, zero_add, sub_zero] using hp.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith [hx.2] : x-0 ≤ t) hs.le) _)
  have bound (x : ℝ) (hx : x ∈ Ico 0 t) : -((V x-eig)*ψ x) ≤ E*s*t := by
    have h := mul_le_mul_of_nonneg_left (hus x ⟨hx.1,hx.2.le⟩) (hE.le.trans hEM)
    nlinarith [mul_nonneg (hV x hx.1) (hψ x hx.1),mul_nonneg (sub_nonneg.mpr hEM) (hψ x hx.1)]
  have h := affine_bound (f:=fun x => -dψ x) (M:=E*s*t) ht
    (fun x hx => (hdd x ⟨hx.1,hx.2.trans htB⟩).neg) bound
  have h0 := hdec t ⟨le_rfl,htB⟩
  change -dψ t ≤ -s+E*s*t*(t-0) at h
  by_contra! hh
  nlinarith [mul_pos hs (sub_pos.mpr hh)]

def allowedEdge (q B eig : ℝ) : ℝ := B-turningRadius q (sqrt eig)

theorem capped_allowed_edge_bounds {q c eig E : ℝ} {ψ dψ : ℝ → ℝ}
    (hc : 0 < c) (hq : max 4 (E+4) ≤ q) (hB : preparationRadius c E ≤ log (c*q))
    (h : CappedPreparation q (log (c*q)) eig E ψ dψ) :
    1/(1+E) ≤ allowedEdge q (log (c*q)) eig ∧
    allowedEdge q (log (c*q)) eig ≤ preparationRadius c E := by
  let B := log (c*q)
  let R := preparationRadius c E
  let r := turningRadius q (sqrt eig)
  let t := max 0 (B-r)
  have h4 := (le_max_left _ _).trans hq
  have hq0 : 0 < q := by linarith
  have hE := h.eigen_pos.le.trans h.eigen_le
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left ..)
  have hb : 0 ≤ B := hR.trans hB
  have hqE := (le_max_right _ _).trans hq
  have hq2 : 0 < q^2-eig := by nlinarith [h.eigen_le,sq_nonneg (q-2)]
  have hp := sqrt_pos.mpr h.eigen_pos
  have hp2 := sq_sqrt h.eigen_pos.le
  have hlt : sqrt eig < q := (sqrt_lt' hq0).mpr (by linarith)
  obtain ⟨hr,hcos⟩ := turningRadius_spec hp hlt
  change 0 < r at hr
  change cosh r = q/sqrt eig at hcos
  have hrP : q / cosh r = sqrt eig := by rw [hcos]; field_simp
  have htB : t ≤ B := max_le hb (by linarith)
  have ht0 : 0 ≤ t := le_max_left _ _
  have hspec (x : ℝ) (hx : x ≤ B) : cappedPotential q B x = (q/cosh (B-x))^2 := by
    rw [cappedPotential,potential,min_eq_left hx,show x-B= -(B-x) by ring,Real.cosh_neg]
  have hallow (x : ℝ) (hx : x ∈ Ico 0 t) : cappedPotential q B x ≤ eig := by
    have ht := lt_max_iff.mp hx.2
    have hz : x < B-r := (ht.resolve_left (not_lt.mpr hx.1))
    rw [hspec x (by linarith), ← hp2, ← hrP]
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left hq0.le (cosh_pos _) (Real.cosh_le_cosh.mpr (by
      rw [abs_of_pos hr,abs_of_nonneg (by linarith : 0≤B-x)]; linarith))
  have hforb (x : ℝ) (hx : x ∈ Icc t B) : eig ≤ cappedPotential q B x := by
    have ht := (le_max_right 0 (B-r)).trans hx.1
    rw [hspec x hx.2,← hp2,← hrP]
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left hq0.le (cosh_pos _) (Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.2),abs_of_pos hr]; linarith))
  have hbr := capped_decaying_branch h.toPreparedEnergy hb (sqrt_pos.mpr hq2) (fun x hx => by
    have he := h.equation x (hb.trans hx)
    change HasDerivAt dψ ((cappedPotential q B x-eig)*ψ x) x at he
    simpa [cappedPotential,potential,min_eq_right hx,Real.sq_sqrt hq2.le] using he)
  have htail : dψ B ≤ 0 := by rw [hbr.1]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) (h.nonneg B hb)
  have hmass := (capped_compact_overlap hc hE hq0 hB h.toPreparedEnergy).1
  have hn : ∃ x ∈ Icc 0 B, 0 < ψ x := by
    by_contra hno
    have hnp (x : ℝ) (hx : x ∈ Icc 0 B) : ψ x ≤ 0 := le_of_not_gt (fun hp => hno ⟨x,hx,hp⟩)
    have hzero : (∫ x in (0:ℝ)..R, x*ψ x) = 0 := by
      calc
        _ = ∫ _x in (0:ℝ)..R, (0:ℝ) := intervalIntegral.integral_congr (fun x hx => by
          rw [uIcc_of_le hR] at hx
          rw [le_antisymm (hnp x ⟨hx.1,hx.2.trans hB⟩) (h.nonneg x hx.1),mul_zero])
        _ = _ := by simp
    have hpos : 0 < 1/(8*(1+E)^2) := by positivity
    change 1/(8*(1+E)^2) ≤ ∫ x in (0:ℝ)..R, x*ψ x at hmass
    linarith only [hzero,hpos,hmass]
  have ht := turning_width_bound ht0 htB h.eigen_pos h.eigen_le h.wall h.nonneg h.pot_nonneg h.deriv
    (fun x hx => h.equation x hx.1) hallow hforb htail hn
  have htpos : 0 < t := by
    by_contra hno
    have hh : t=0 := le_antisymm (le_of_not_gt hno) ht0
    rw [hh] at ht
    norm_num at ht
  have heq : t = B-r := max_eq_right ((lt_max_iff.mp htpos).resolve_left (lt_irrefl _)).le
  have hl : 1/(1+E) ≤ t := by
    apply (div_le_iff₀ (by positivity)).mpr
    by_contra hno
    have hh : t*(1+E) < 1 := lt_of_not_ge hno
    have hEt : E*t < 1 := by nlinarith only [hh,htpos]
    nlinarith only [hh,ht,mul_lt_mul_of_pos_right hEt htpos, mul_nonneg hE htpos.le]
  have hrle : B-r ≤ R := by
    by_contra hno
    have hh : R < B-r := lt_of_not_ge hno
    have hfloor := capped_tail_floor hc hq0 hB (le_refl R)
    have hlower : 2*(1+E) ≤ exp R/c := by
      apply (le_div_iff₀ hc).2
      have h1 := Real.exp_le_exp.mpr (le_max_right 1 (log (2*c*(1+E))))
      rw [exp_log (by positivity)] at h1
      change 2*c*(1+E) ≤ exp R at h1
      linarith
    have hu := hallow R ⟨hR,by rw [heq]; exact hh⟩
    change (exp R/c)^2 ≤ cappedPotential q B R at hfloor
    nlinarith [pow_le_pow_left₀ (by positivity : 0≤2*(1+E)) hlower 2,h.eigen_le,sq_nonneg E]
  change 1/(1+E) ≤ B-r ∧ B-r ≤ R
  rw [heq] at hl
  exact ⟨hl,hrle⟩

end ABCFormal.PoschlSeries
