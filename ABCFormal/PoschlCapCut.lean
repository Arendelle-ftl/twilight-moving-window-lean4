import ABCFormal.PoschlCapOverlap
import ABCFormal.PoschlWellCut

/-! Exact threshold coefficient for a positive normalized capped eigenstate
and an L² observation window. The complete source, including its evanescent
tail, is integrated in the original right-Jost density. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries
open ABCFormal.PoschlTeller

def windowNorm (q B R : ℝ) : ℝ :=
  sqrt (∫ x in (0:ℝ)..R, ((regularValue (q^2) B 0 x).re)^2)

def cappedCutNorm (q B R : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  innerCutConstant * sqrt (∫ x in (0:ℝ)..R,
    ‖∫ y in Ioi (0:ℝ), densityFactor (q^2) B x y 0*(ψ y:ℂ)‖^2)

theorem cappedCutNorm_factor (q B R : ℝ) (ψ : ℝ → ℝ) :
    cappedCutNorm q B R ψ = innerCutConstant *
      |capOverlap q B ψ/(realProfile (q^2) (wallArgument B 0))^2| * windowNorm q B R := by
  let u := fun x => (regularValue (q^2) B 0 x).re
  let F := realProfile (q^2) (wallArgument B 0)
  let O := capOverlap q B ψ
  have hf : rightJost (q^2) B 0 0 = (F:ℂ) := by simp [rightJost,F,profile_zero_eq]
  have hxy (x y : ℝ) : densityFactor (q^2) B x y 0 * (ψ y:ℂ) =
      ((((u x/F^2)*(u y*ψ y)):ℝ):ℂ) := by
    simp only [densityFactor,neg_zero,hf,u,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_pow,regularValue_zero_isReal]
    ring
  have hx (x : ℝ) : (∫ y in Ioi (0:ℝ), densityFactor (q^2) B x y 0*(ψ y:ℂ)) =
      (((O/F^2*u x):ℝ):ℂ) := by
    simp only [hxy,integral_complex_ofReal,integral_const_mul]
    change (((u x/F^2*O):ℝ):ℂ) = _
    congr 1
    ring
  have hnorm (x : ℝ) : ‖∫ y in Ioi (0:ℝ), densityFactor (q^2) B x y 0*(ψ y:ℂ)‖^2 =
      (O/F^2)^2*(u x)^2 := by rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
  simp only [cappedCutNorm, hnorm, intervalIntegral.integral_const_mul,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]
  change innerCutConstant * (|O/F^2| * windowNorm q B R) = _
  rw [← mul_assoc]

theorem regular_window_bounds {q c R r S : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hr : 0 < r) (hrR : r ≤ R) (hRS : R ≤ S) :
    sqrt ((r/2)^3) ≤ windowNorm q (log (c*q)) R ∧
    windowNorm q (log (c*q)) R ≤ sqrt (S*exp ((1+(2*exp S/c)^2)*S)^2) := by
  let B := log (c*q)
  let u := fun x => (regularValue (q^2) B 0 x).re
  let M := exp ((1+(2*exp S/c)^2)*S)
  obtain ⟨v,hs⟩ := regularValue_zero_real_IVP (sq_pos_of_pos hq) B
  have hV (x : ℝ) (_ : 0 ≤ x) : 0 ≤ q^2 / cosh (x-B)^2 := by positivity
  have hu x (hx : x ∈ Icc 0 R) : x ≤ u x ∧ u x ≤ M := compact_regular_bounds hs hV (sq_nonneg _)
    (fun x hx => cavity_potential_bound hc hq hx.2) ⟨hx.1,hx.2.trans hRS⟩
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable (fun x => u x^2) volume a b :=
    ((hs.u_cont.pow 2).mono (fun x (hx : x ∈ Icc a b) => ha.trans hx.1)).intervalIntegrable_of_Icc hab
  have hR := hr.le.trans hrR
  have h1 := intervalIntegral.integral_mono_on (μ:=volume) (show r/2 ≤ r by linarith)
    (intervalIntegrable_const (c:=(r/2)^2)) (hi (by linarith) (by linarith))
    (fun x hx => pow_le_pow_left₀ (by positivity) (hx.1.trans (hu x ⟨(by linarith [hx.1]),hx.2.trans hrR⟩).1) 2)
  have h2 := intervalIntegral.integral_mono_interval (μ:=volume) (show 0 ≤ r/2 by positivity) (show r/2≤r by linarith)
    hrR (Eventually.of_forall (fun x => sq_nonneg (u x))) (hi (by norm_num) hR)
  have h3 := intervalIntegral.integral_mono_on (μ:=volume) hR (hi (by norm_num) hR)
    (intervalIntegrable_const (c:=M^2)) (fun x hx => pow_le_pow_left₀ (hx.1.trans (hu x hx).1) (hu x hx).2 2)
  simp only [intervalIntegral.integral_const, smul_eq_mul,sub_zero] at h1 h3
  constructor
  · apply Real.sqrt_le_sqrt
    convert h1.trans h2 using 1
    ring
  · exact Real.sqrt_le_sqrt (h3.trans (mul_le_mul_of_nonneg_right hRS (sq_nonneg _)))

theorem windowNorm_pos {q B R : ℝ} (hq : 0 < q) (hR : 0 < R) : 0 < windowNorm q B R := by
  set c := exp B/q
  have hc : 0 < c := div_pos (exp_pos _) hq
  have hl : log (c*q) = B := by dsimp [c]; rw [div_mul_cancel₀ _ hq.ne',log_exp]
  have h := (regular_window_bounds hc hq hR le_rfl le_rfl).1
  rw [hl] at h
  exact (Real.sqrt_pos.mpr (by positivity)).trans_le h

theorem capped_window_cut_action {c E s : ℝ} {eig R : ℝ → ℝ} {ψ dψ : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hE : 0 ≤ E)
    (h : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q))
    (hR : ∀ᶠ q in atTop, 0 < R q)
    (hobs : Tendsto (fun q : ℝ => log (windowNorm q (log (c*q)) (R q))/(π*q)) atTop (𝓝 s)) :
    Tendsto (fun q : ℝ => log (cappedCutNorm q (log (c*q)) (R q) (ψ q))/(π*q)) atTop (𝓝 (s-2)) := by
  have hB := Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hs : Tendsto (fun q : ℝ => π*q) atTop atTop := tendsto_id.const_mul_atTop pi_pos
  have hC := (tendsto_const_nhds (x:=log innerCutConstant)).div_atTop hs
  have hh := ((hC.add (capped_overlap_log_cost hc hE h)).sub ((cavity_wall_log_limit hc).const_mul 2)).add hobs
  rw [show (0:ℝ)+0-2*1+s=s-2 by ring] at hh
  apply hh.congr'
  filter_upwards [h,hR,eventually_ge_atTop (max 4 (E+4)),eventually_gt_atTop (0:ℝ),
    hB.eventually_ge_atTop (preparationRadius c E)] with q hq hr hh hq0 hb
  let B := log (c*q)
  have hO : 0 < capOverlap q B (ψ q) := lt_of_lt_of_le (by positivity) (capped_overlap_bounds hc hh hb hq).2.1
  have hF := realProfile_pos (sq_nonneg q) B
  have hC0 : 0 < innerCutConstant := by unfold innerCutConstant; positivity
  change _ = log (cappedCutNorm q B (R q) (ψ q))/(π*q)
  rw [cappedCutNorm_factor, abs_of_pos (div_pos hO (sq_pos_of_pos hF)),
    Real.log_mul (mul_pos hC0 (div_pos hO (sq_pos_of_pos hF))).ne' (windowNorm_pos hq0 hr).ne',
    Real.log_mul hC0.ne' (div_pos hO (sq_pos_of_pos hF)).ne',Real.log_div hO.ne' (sq_pos_of_pos hF).ne',Real.log_pow]
  dsimp [B]
  ring

theorem capped_crest_cut_action {c E : ℝ} {eig : ℝ → ℝ} {ψ dψ : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hE : 0 ≤ E)
    (h : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q)) :
    Tendsto (fun q : ℝ => log (cappedCutNorm q (log (c*q)) (log (c*q)) (ψ q))/(π*q))
      atTop (𝓝 (-(3:ℝ)/2)) := by
  have hB : Tendsto (fun q : ℝ => log (c*q)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hsub : Tendsto (fun q : ℝ => log (c*q)/q) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x:=log c)).div_atTop (tendsto_id (α:=ℝ))
    have h2 : Tendsto (fun q : ℝ => log q/q) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    apply (show Tendsto _ _ (𝓝 (0:ℝ)) from by simpa using h1.add h2).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    simp only [Real.log_mul hc.ne' hq.ne',add_div]
  have hu := (crestWellNorm_log_cost hB hsub).div_const π
  have hobs : Tendsto (fun q : ℝ => log (windowNorm q (log (c*q)) (log (c*q)))/(π*q)) atTop (𝓝 (1/2)) := by
    rw [show (1:ℝ)/2=(π/2)/π by field_simp]
    apply hu.congr
    intro q
    dsimp [windowNorm,crestWellNorm]
    ring
  convert capped_window_cut_action hc hE h (hB.eventually_gt_atTop 0) hobs using 2
  norm_num

theorem capped_inner_cut_action {c E r S : ℝ} {eig R : ℝ → ℝ} {ψ dψ : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hE : 0 ≤ E)
    (h : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q))
    (hr : 0 < r) (hR : ∀ᶠ q in atTop, r ≤ R q ∧ R q ≤ S) :
    Tendsto (fun q : ℝ => log (cappedCutNorm q (log (c*q)) (R q) (ψ q))/(π*q)) atTop (𝓝 (-2)) := by
  have hobs := log_squeeze (show 0 < sqrt ((r/2)^3) by positivity)
    ((hR.and (eventually_gt_atTop (0:ℝ))).mono fun q ⟨hR,hq⟩ => regular_window_bounds hc hq hr hR.1 hR.2)
  simpa using capped_window_cut_action hc hE h (hR.mono fun q hr' => hr.trans_le hr'.1) hobs

end ABCFormal.PoschlSeries
