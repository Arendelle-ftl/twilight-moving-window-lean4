import ABCFormal.PoschlCrest

/-! The half-line well norm at threshold when the observation interval reaches
the barrier crest. A layer of length 1/(4q) controls its lower bound. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries

theorem well_integral_bounds {V u v : ℝ → ℝ} (hs : ABCFormal.DirichletZeroSolution V u v)
    {q B : ℝ} (hq : 1 ≤ q) (hB : 1 ≤ B) (hV : ∀ x, 0 ≤ x → 0 ≤ V x)
    (hder : ∀ x ∈ Icc 0 B, v x ≤ 1+q*u x) :
    (u B)^2/(16*q) ≤ (∫ x in (0:ℝ)..B, u x^2) ∧
    (∫ x in (0:ℝ)..B, u x^2) ≤ B*(u B)^2 := by
  have hq0 : 0 < q := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hu1 : 1 ≤ u B := hB.trans (hs.lower_bounds hV B hB0).1
  have hu0 (x : ℝ) (hx : 0 ≤ x) := hx.trans (hs.lower_bounds hV x hx).1
  have huB (x : ℝ) (hx : x ∈ Icc 0 B) : u x ≤ u B := by
    apply image_le_of_deriv_right_le_deriv_boundary (f := fun _ => u x)
      (f' := fun _ => 0) (a:=x) (b:=B) continuousOn_const (fun y _ => hasDerivWithinAt_const ..) le_rfl
      (hs.u_cont.mono (fun _ hz => hx.1.trans hz.1))
      (fun z hz => hs.u_right z (hx.1.trans hz.1))
      (fun z hz => zero_le_one.trans (hs.lower_bounds hV z (hx.1.trans hz.1)).2)
      (right_mem_Icc.mpr hx.2)
  let δ := 1/(4*q)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity : 0<4*q)).mpr (by linarith)
  have ha : 0 ≤ B-δ := by linarith
  have hab : B-δ ≤ B := by linarith
  have high : ∀ x ∈ Icc (B-δ) B, u B/2 ≤ u x := by
    intro x hx
    have hx0 := ha.trans hx.1
    have hD (z : ℝ) (hz : z ∈ Ico x B) : v z ≤ 2*q*u B := by
      have hmem : z ∈ Icc 0 B := ⟨hx0.trans hz.1,hz.2.le⟩
      have hle := mul_le_mul_of_nonneg_left (huB z hmem) hq0.le
      have hqu := one_le_mul_of_one_le_of_one_le hq hu1
      linarith [hder z hmem]
    have hlin (z : ℝ) : HasDerivAt (fun y => u x+(2*q*u B)*(y-x)) (2*q*u B) z := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id z).sub_const x).const_mul (2*q*u B)).const_add (u x)
    have hd := image_le_of_deriv_right_le_deriv_boundary
      (f:=u) (f':=v) (B:=fun z => u x+(2*q*u B)*(z-x)) (B':=fun _ => 2*q*u B) (a:=x) (b:=B)
      (hs.u_cont.mono (fun _ hz => hx0.trans hz.1)) (fun z hz => hs.u_right z (hx0.trans hz.1))
      (by simp) (by fun_prop) (fun z _ => (hlin z).hasDerivWithinAt) hD (right_mem_Icc.mpr hx.2)
    have hl : (2*q*u B)*(B-x) ≤ (2*q*u B)*δ :=
      mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)
    have heq : (2*q*u B)*δ = u B/2 := by dsimp [δ]; field_simp; ring
    rw [heq] at hl
    nlinarith only [hl,hd]
  have hc := hs.u_cont.pow 2
  have hi (a : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ B) : IntervalIntegrable (fun x => u x^2) volume a B :=
    (hc.mono (fun z (hz : z ∈ Icc a B) => ha0.trans hz.1)).intervalIntegrable_of_Icc hab
  constructor
  · have hsmall := intervalIntegral.integral_mono_on (μ:=volume) hab
      (intervalIntegrable_const (a:=B-δ) (b:=B) (c:=(u B/2)^2)) (hi (B-δ) ha hab)
      (fun x hx => pow_le_pow_left₀ (by positivity) (high x hx) 2)
    have hbig := intervalIntegral.integral_mono_interval (μ:=volume) ha hab le_rfl
      (Filter.Eventually.of_forall (fun x => sq_nonneg (u x))) (hi 0 le_rfl hB0)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hsmall
    apply le_trans _ (hsmall.trans hbig)
    dsimp [δ]
    apply le_of_eq
    ring
  · have h := intervalIntegral.integral_mono_on (μ:=volume) hB0 (hi 0 le_rfl hB0)
      (intervalIntegrable_const (a:=0) (b:=B) (c:=(u B)^2))
      (fun x hx => pow_le_pow_left₀ (hu0 x hx.1) (huB x hx) 2)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using h

/-- L² norm of the real regular threshold solution on the entire [0,B] well. -/
def crestWellNorm (q B : ℝ) : ℝ :=
  sqrt (∫ x in (0:ℝ)..B, ((regularValue (q^2) B 0 x).re)^2)

theorem crestWellNorm_log_bounds {q B : ℝ} (hq : 1 ≤ q) (hB : 1 ≤ B) :
    log ((regularValue (q^2) B 0 B).re) - (log 16 + log q)/2 ≤ log (crestWellNorm q B) ∧
    log (crestWellNorm q B) ≤ log ((regularValue (q^2) B 0 B).re) + log B/2 := by
  let u := fun x => (regularValue (q^2) B 0 x).re
  have hq0 : 0 < q := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨v,hs⟩ := regularValue_zero_real_IVP (sq_pos_of_pos hq0) B
  have hV (x : ℝ) (_ : 0 ≤ x) : 0 ≤ q^2 / cosh (x-B)^2 := by positivity
  have hcap (x : ℝ) (_ : 0 ≤ x) : q^2 / cosh (x-B)^2 ≤ q^2 :=
    div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_cosh _))
  have huB : 0 < u B := hB0.trans_le (hs.lower_bounds hV B hB0.le).1
  obtain ⟨hl,hh⟩ := well_integral_bounds hs hq hB hV (fun x hx => slope_le_one_add hq0.le hs hV hcap hx.1)
  let I := ∫ x in (0:ℝ)..B, (u x)^2
  have hI : 0 < I := (div_pos (sq_pos_of_pos huB) (by positivity)).trans_le hl
  have h1 := Real.log_le_log (div_pos (sq_pos_of_pos huB) (by positivity)) hl
  have h2 := Real.log_le_log hI hh
  change log ((u B)^2/(16*q)) ≤ log I at h1
  change log I ≤ log (B*(u B)^2) at h2
  rw [Real.log_div (sq_pos_of_pos huB).ne' (by positivity),Real.log_mul (by norm_num) hq0.ne',Real.log_pow] at h1
  rw [Real.log_mul hB0.ne' (sq_pos_of_pos huB).ne',Real.log_pow] at h2
  norm_num at h1 h2
  change log (u B) - (log 16+log q)/2 ≤ log (sqrt I) ∧ log (sqrt I) ≤ log (u B)+log B/2
  rw [Real.log_sqrt hI.le]
  constructor <;> linarith

/-- Along B→∞, B=o(q), the crest-inclusive well norm supplies half the
barrier action in the exponent of the threshold amplitude. -/
theorem crestWellNorm_log_cost {B : ℝ → ℝ} (hB : Tendsto B atTop atTop)
    (hsub : Tendsto (fun q => B q/q) atTop (𝓝 0)) :
    Tendsto (fun q : ℝ => log (crestWellNorm q (B q))/q) atTop (𝓝 (π/2)) := by
  let U := fun q => (regularValue (q^2) (B q) 0 (B q)).re
  have hu : Tendsto (fun q : ℝ => log (U q)/q) atTop (𝓝 (π/2)) := crest_log_cost hB hsub
  have hconst : Tendsto (fun q : ℝ => log 16/q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlog : Tendsto (fun q : ℝ => log q/q) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have lo : Tendsto (fun q : ℝ => log (U q)/q - (log 16/q+log q/q)/2) atTop (𝓝 (π/2)) := by
    simpa using hu.sub ((hconst.add hlog).div_const 2)
  have hi : Tendsto (fun q : ℝ => log (U q)/q + (log q/q)/2) atTop (𝓝 (π/2)) := by
    simpa using hu.add (hlog.div_const 2)
  have he : ∀ᶠ q : ℝ in atTop, B q/q < 1 := hsub.eventually (gt_mem_nhds (by norm_num))
  have bounds : ∀ᶠ q : ℝ in atTop, log (U q)/q-(log 16/q+log q/q)/2 ≤ log (crestWellNorm q (B q))/q ∧
       log (crestWellNorm q (B q))/q ≤ log (U q)/q + (log q/q)/2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ), hB.eventually_ge_atTop 1,he] with q hq hb hrel
    have hq0 : 0 < q := by linarith
    have hb0 : 0 < B q := by linarith
    have hbq : B q ≤ q := by
      have ht := (div_lt_one hq0).mp hrel
      exact ht.le
    obtain ⟨hl,hh⟩ := crestWellNorm_log_bounds hq hb
    have h1 := div_le_div_of_nonneg_right hl hq0.le
    have h2 := div_le_div_of_nonneg_right (hh.trans
      (add_le_add_right (div_le_div_of_nonneg_right (log_le_log hb0 hbq) (by norm_num : (0:ℝ)≤2)) _)) hq0.le
    constructor
    · convert h1 using 1; dsimp [U]; ring
    · convert h2 using 1; dsimp [U]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (bounds.mono fun q h => h.1) (bounds.mono fun q h => h.2)

end ABCFormal.PoschlSeries
