import ABCFormal.PoschlSlopeResult
import ABCFormal.PoschlPoleInner
import ABCFormal.PoschlCapTwilight
import ABCFormal.PoschlMassResult

/-! Spatial norms of the actual complex pole mode. A true pole gives a
pointwise subexponential envelope after division by the wall derivative. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries
open ABCFormal.PoschlTeller

def poleMajor (q c : ℝ) (p : ℂ) : ℝ :=
  (3*(1+c^2))*q^4*exp (π*q)/‖wallSlope q c p‖

theorem pole_major {q c : ℝ} (hq : 1 ≤ q) (hc : 0 < c) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (hn : p ≠ 0) (hz : rightJost (q^2) (log (c*q)) p 0=0) {x : ℝ} (hx : 0 ≤ x) :
    ‖pairRegular (q^2) (log (c*q)) p x‖ ≤ poleMajor q c p * exp x := by
  let B := log (c*q)
  have hq0 : 0 < q := by linarith
  have him : -p.im ≤ 1 := (neg_le_abs _).trans ((Complex.abs_im_le_norm p).trans (hp.trans (by norm_num)))
  have hphex : ‖Complex.exp (Complex.I*p*x)‖ ≤ exp x := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,mul_zero,sub_zero,zero_sub]
    exact mul_le_of_le_one_left hx him
  have hB : exp (2*B) = (c*q)^2 := by
    rw [show 2*B=log ((c*q)^2) by dsimp [B]; rw [Real.log_pow]; norm_num,exp_log (by positivity)]
  have hslope := norm_pos_iff.mpr (pole_spatial_slope_ne (sq_nonneg q) hp hn B hz)
  have hmul := congrArg norm (pairRegular_at_pole (sq_nonneg q) hp hn B hz x)
  rw [norm_mul] at hmul
  have hprof := profile_mass_bound (q:=q) (B:=B) hq hx hp
  rw [hB] at hprof
  have hr : ‖rightJost (q^2) B p x‖ ≤ exp x*((3*(1+c^2))*q^4*exp (π*q)) := by
    unfold rightJost
    rw [norm_mul]
    apply (mul_le_mul hphex hprof (norm_nonneg _) (exp_pos _).le).trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hq2 : 1 ≤ q^2 := one_le_pow₀ hq
    calc
      _ ≤ (3*q^2)*exp (π*q)*((1+c^2)*q^2) := by gcongr <;> nlinarith [sq_nonneg c]
      _ = _ := by ring
  change _ ≤ ((3*(1+c^2))*q^4*exp (π*q)/‖rightJostSlope (q^2) B p 0‖)*exp x
  rw [div_mul_eq_mul_div,le_div_iff₀ hslope,mul_comm _ ‖rightJostSlope (q^2) B p 0‖,← hmul,mul_comm]
  exact hr

theorem pole_major_action {c p₀ : ℝ} {p : ℝ → ℂ} (hc : 0 < c)
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (log (c*q)) (p q) 0 = 0) :
    Tendsto (fun q : ℝ => log (poleMajor q c (p q))/(π*q)) atTop (𝓝 0) := by
  obtain ⟨hd,_,hne⟩ := cavity_pole_slope_actions hc hp₀ hp₁ hlim hzero
  have hscale : Tendsto (fun q : ℝ => π*q) atTop atTop := tendsto_id.const_mul_atTop pi_pos
  have hh := ((tendsto_const_nhds (x:=log (3*(1+c^2)))).div_atTop hscale)
  have hlog : Tendsto (fun q : ℝ => log q/q) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := ((hh.add (hlog.const_mul (4/π))).add (tendsto_const_nhds (x:=(1:ℝ)))).sub hd
  norm_num at h
  apply h.congr'
  filter_upwards [hne,eventually_gt_atTop (0:ℝ)] with q hn hq
  dsimp only [poleMajor]
  rw [Real.log_div (by positivity) hn.1.ne',Real.log_mul (by positivity) (exp_ne_zero _),
    Real.log_mul (by positivity : (3*(1+c^2))≠0) (pow_ne_zero _ hq.ne'),Real.log_pow,log_exp]
  field_simp [Real.pi_pos.ne']; norm_num; ring

def poleWindowNorm (q c R : ℝ) (p : ℂ) : ℝ :=
  sqrt (∫ x in (0:ℝ)..R, ‖pairRegular (q^2) (log (c*q)) p x‖^2)

theorem pole_norm_bounds {q c r R : ℝ} (hc : 0 < c) (hq : 1 ≤ q) {p : ℂ}
    (hp : ‖p‖ ≤ 1/2) (hn : p ≠ 0) (hz : rightJost (q^2) (log (c*q)) p 0 = 0)
    (hr : 0 < r) (hrR : r ≤ R) (hrsmall : r ≤ poleInnerRadius c) (hRB : R ≤ log (c*q)) :
    sqrt (r^3/32) ≤ poleWindowNorm q c R p ∧
      poleWindowNorm q c R p ≤ c^2*q^2*poleMajor q c p + poleMajor q c p := by
  let B := log (c*q)
  let u := pairRegular (q^2) B p
  let M := poleMajor q c p
  have hq0 : 0 < q := by linarith
  have hR := hr.le.trans hrR
  have hB := hR.trans hRB
  obtain ⟨v,_,_,hd⟩ := pairRegular_spatial_IVP (sq_nonneg q) hp hn B
  have hC : Continuous u := continuous_iff_continuousAt.mpr (fun x => (hd x).1.continuousAt)
  have hM : 0 ≤ M := by dsimp [M,poleMajor]; positivity
  have hb (x : ℝ) (hx : x ∈ Icc (r/2) r) : r/4 ≤ ‖u x‖ := by
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hh := cavity_pairRegular_inner hc hq0 hp hn ⟨hx0,hx.2.trans hrsmall⟩
    have hh1 := norm_sub_norm_le (x:ℂ) (u x)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx0,norm_sub_rev] at hh1
    change ‖u x-(x:ℂ)‖ ≤ x/2 at hh
    linarith [hx.1]
  have hle (x : ℝ) (hx : x ∈ Icc 0 R) : ‖u x‖ ≤ M*(c*q) := by
    refine (pole_major hq hc hp hn hz hx.1).trans ?_
    have hxB := exp_le_exp.mpr (hx.2.trans hRB)
    rw [exp_log (mul_pos hc hq0)] at hxB
    exact mul_le_mul_of_nonneg_left hxB hM
  have h1 := intervalIntegral.integral_mono_on (μ:=volume) (show r/2 ≤ r by linarith)
    (intervalIntegrable_const (c:=(r/4)^2)) ((hC.norm.pow 2).intervalIntegrable _ _)
    (fun x hx => pow_le_pow_left₀ (by positivity) (hb x hx) 2)
  have h2 := intervalIntegral.integral_mono_interval (μ:=volume) (show 0 ≤ r/2 by positivity) (show r/2≤r by linarith)
    hrR (Eventually.of_forall (fun x => sq_nonneg ‖u x‖)) ((hC.norm.pow 2).intervalIntegrable _ _)
  have h3 := intervalIntegral.integral_mono_on (μ:=volume) hR ((hC.norm.pow 2).intervalIntegrable _ _)
    (intervalIntegrable_const (c:=(M*(c*q))^2)) (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hle x hx) 2)
  simp only [intervalIntegral.integral_const, smul_eq_mul,sub_zero] at h1 h3
  constructor
  · apply Real.sqrt_le_sqrt
    convert h1.trans h2 using 1
    ring
  · change sqrt _ ≤ (c^2*q^2)*M+M
    apply (Real.sqrt_le_iff).2 ⟨by positivity,?_⟩
    apply h3.trans
    have hh := hRB.trans (log_le_self (mul_nonneg hc.le hq0.le))
    have ha : c*q ≤ (c*q)^2+1 := by nlinarith [sq_nonneg (c*q-1)]
    have h1 := mul_le_mul_of_nonneg_right (hh.trans ha) (sq_nonneg (M*(c*q)))
    nlinarith only [h1,sq_nonneg M,mul_nonneg (sq_nonneg (c*q)) (sq_nonneg M)]

/-- Any observation interval bounded below by a positive length and lying
within the crest has zero pole-mode norm action, including the two physical
windows in the capped preparation theorem. -/
theorem pole_window_action {c p₀ r : ℝ} {R : ℝ → ℝ} {p : ℝ → ℂ} (hc : 0 < c)
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (log (c*q)) (p q) 0 = 0)
    (hr : 0 < r) (hR : ∀ᶠ q in atTop, r ≤ R q ∧ R q ≤ log (c*q)) :
    Tendsto (fun q : ℝ => log (poleWindowNorm q c (R q) (p q))/(π*q)) atTop (𝓝 0) ∧
    ∀ᶠ q in atTop, 0 < poleWindowNorm q c (R q) (p q) := by
  let d := min r (poleInnerRadius c)
  have hd : 0 < d := lt_min hr (poleInnerRadius_pos _)
  have hpn : ‖(p₀:ℂ)‖ < 1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀]
  have bounds : ∀ᶠ q in atTop, sqrt (d^3/32) ≤ poleWindowNorm q c (R q) (p q) ∧
      poleWindowNorm q c (R q) (p q) ≤ ((1+c^2)*q^2)*poleMajor q c (p q) ∧ 0 < poleMajor q c (p q) := by
    filter_upwards [hR,hlim.norm.eventually (gt_mem_nhds hpn),eventually_ge_atTop (1:ℝ),hzero,
      hlim.eventually_ne (Complex.ofReal_ne_zero.mpr hp₀.ne')] with q hR hp hq hz hn
    obtain ⟨hl,hu⟩ := pole_norm_bounds hc hq hp.le hn hz hd ((min_le_left ..).trans hR.1) (min_le_right ..) hR.2
    have hm : 0 < poleMajor q c (p q) := div_pos (by positivity)
      (norm_pos_iff.mpr (pole_spatial_slope_ne (sq_nonneg q) hp.le hn _ hz))
    refine ⟨hl,hu.trans ?_,hm⟩
    have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hq) hm.le
    nlinarith only [hh]
  have hd0 : 0 < sqrt (d^3/32) := by positivity
  have hscale : Tendsto (fun q : ℝ => π*q) atTop atTop := tendsto_id.const_mul_atTop pi_pos
  have hl := (tendsto_const_nhds (x:=log (sqrt (d^3/32)))).div_atTop hscale
  have hlog : Tendsto (fun q : ℝ => log q/q) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hh := (((tendsto_const_nhds (x:=log (1+c^2))).div_atTop hscale).add (hlog.const_mul (2/π))).add
    (pole_major_action hc hp₀ hp₁ hlim hzero)
  simp only [mul_zero,add_zero] at hh
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_,bounds.mono (fun q h => hd0.trans_le h.1)⟩
  · filter_upwards [bounds,eventually_gt_atTop (0:ℝ)] with q hb hq
    exact div_le_div_of_nonneg_right (log_le_log hd0 hb.1) (mul_pos pi_pos hq).le
  · filter_upwards [bounds,eventually_gt_atTop (0:ℝ)] with q hb hq
    have h := Real.log_le_log (hd0.trans_le hb.1) hb.2.1
    rw [Real.log_mul (by positivity) hb.2.2.ne',Real.log_mul (by positivity) (pow_ne_zero _ hq.ne'),Real.log_pow] at h
    apply (div_le_div_of_nonneg_right h (mul_pos pi_pos hq).le).trans_eq
    push_cast
    ring

end ABCFormal.PoschlSeries
