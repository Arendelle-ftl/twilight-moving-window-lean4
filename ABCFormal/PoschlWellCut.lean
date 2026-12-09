import ABCFormal.PoschlWell
import ABCFormal.PoschlInner

/-! The norm of the threshold coefficient on the entire well, from a fixed
preparation supported on the well side. The threshold density is integrated
against the source before taking its spatial L² norm. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries

def crestCutNorm (q B R : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  innerCutConstant * sqrt (∫ x in (0:ℝ)..B,
    ‖∫ y in (0:ℝ)..R, densityFactor (q^2) B x y 0*(ψ y:ℂ)‖^2)

theorem crestCutNorm_factor (q B R : ℝ) (ψ : ℝ → ℝ) :
    crestCutNorm q B R ψ = innerCutConstant *
      |innerOverlap (q^2) B R ψ/(realProfile (q^2) (wallArgument B 0))^2| * crestWellNorm q B := by
  let u := fun x => (regularValue (q^2) B 0 x).re
  let F := realProfile (q^2) (wallArgument B 0)
  let O := innerOverlap (q^2) B R ψ
  have hf : rightJost (q^2) B 0 0 = (F:ℂ) := by simp [rightJost,F,profile_zero_eq]
  have hxy (x y : ℝ) : densityFactor (q^2) B x y 0 * (ψ y:ℂ) =
      ((((u x/F^2)*(u y*ψ y)):ℝ):ℂ) := by
    simp only [densityFactor,neg_zero,hf,u,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_pow,regularValue_zero_isReal]
    ring
  have hx (x : ℝ) : (∫ y in (0:ℝ)..R, densityFactor (q^2) B x y 0*(ψ y:ℂ)) =
      (((O/F^2*u x):ℝ):ℂ) := by
    simp only [hxy,intervalIntegral.integral_ofReal,intervalIntegral.integral_const_mul]
    change (((u x/F^2*O):ℝ):ℂ) = _
    congr 1
    ring
  have hnorm (x : ℝ) : ‖∫ y in (0:ℝ)..R, densityFactor (q^2) B x y 0*(ψ y:ℂ)‖^2 =
      (O/F^2)^2*(u x)^2 := by rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
  simp only [crestCutNorm, hnorm, intervalIntegral.integral_const_mul,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]
  change innerCutConstant * (|O/F^2| * crestWellNorm q B) = _
  rw [← mul_assoc]

private theorem log_wall_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ => log (c*q)/q) atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x:=log c)).div_atTop (tendsto_id (α:=ℝ))
  have h2 : Tendsto (fun q : ℝ => log q/q) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := h1.add h2
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  simp only [id_eq,Real.log_mul hc.ne' hq.ne',add_div]

theorem crestCutNorm_log_cost {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R)
    {ψ : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 R)) (hψ : ∀ x ∈ Icc 0 R, 0 ≤ ψ x)
    (hsource : 0 < ∫ x in (0:ℝ)..R, x*ψ x) :
    Tendsto (fun q : ℝ => log (crestCutNorm q (log (c*q)) R ψ)/(π*q)) atTop (𝓝 (-3/2)) := by
  let B := fun q : ℝ => log (c*q)
  have hB : Tendsto B atTop atTop := Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hU := (crestWellNorm_log_cost hB (log_wall_scale hc)).div_const π
  have hO := log_squeeze hsource ((eventually_gt_atTop (0:ℝ)).mono fun _ hq =>
    innerOverlap_bounds hc hq hR hψc hψ)
  have hS : Tendsto (fun q : ℝ => π*q) atTop atTop := tendsto_id.const_mul_atTop pi_pos
  have hC := (tendsto_const_nhds (x:=log innerCutConstant)).div_atTop hS
  have h := ((hC.add hO).sub ((cavity_wall_log_limit hc).const_mul 2)).add hU
  have hv : 0+0-2*1+(π/2)/π = -(3:ℝ)/2 := by field_simp [pi_pos.ne']; ring
  rw [hv] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ),hB.eventually_ge_atTop 1] with q hq hb
  have hq0 : 0 < q := by linarith
  have hW : 0 < crestWellNorm q (B q) := by
    obtain ⟨v,hs⟩ := regularValue_zero_real_IVP (sq_pos_of_pos hq0) (B q)
    have hV (x : ℝ) (_ : 0 ≤ x) : 0 ≤ q^2 / cosh (x-B q)^2 := by positivity
    have hcap (x : ℝ) (_ : 0 ≤ x) : q^2 / cosh (x-B q)^2 ≤ q^2 :=
      div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_cosh _))
    have h := (well_integral_bounds hs hq hb hV
      (fun x hx => slope_le_one_add hq0.le hs hV hcap hx.1)).1
    have hu := (hs.lower_bounds hV (B q) (by linarith)).1
    exact Real.sqrt_pos.mpr ((div_pos (sq_pos_of_pos (by linarith)) (by positivity)).trans_le h)
  have hOq := hsource.trans_le (innerOverlap_bounds hc hq0 hR hψc hψ).1
  have hF := realProfile_pos (sq_nonneg q) (B q)
  have hC0 : 0 < innerCutConstant := by unfold innerCutConstant; positivity
  change _ = log (crestCutNorm q (B q) R ψ)/(π*q)
  rw [crestCutNorm_factor, abs_of_pos (div_pos hOq (sq_pos_of_pos hF)),
    Real.log_mul (mul_pos hC0 (div_pos hOq (sq_pos_of_pos hF))).ne' hW.ne',
    Real.log_mul hC0.ne' (div_pos hOq (sq_pos_of_pos hF)).ne',
    Real.log_div hOq.ne' (sq_pos_of_pos hF).ne',Real.log_pow]
  dsimp [B]
  ring

/-- The whole-well, crest-inclusive observer with a fixed compactly supported
inner preparation has coefficient nine given the pole-width and residue laws. -/
theorem crest_well_preparation_envelope {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R)
    {ψ : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 R)) (hψ : ∀ x ∈ Icc 0 R, 0 ≤ ψ x)
    (hsource : 0 < ∫ x in (0:ℝ)..R, x*ψ x) {a γ : ℝ → ℝ}
    (ha : ∀ᶠ q in atTop, 0 < a q)
    (hweight : Tendsto (fun q : ℝ => log (a q)/(π*q)) atTop (𝓝 0))
    (hwidth : Tendsto (fun q : ℝ => log (1/γ q)/(π*q)) atTop (𝓝 2)) :
    Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (a q)
      (crestCutNorm q (log (c*q)) R ψ) (γ q))/(π*q)) atTop (𝓝 9) := by
  let D := fun q : ℝ => crestCutNorm q (log (c*q)) R ψ
  have hd : Tendsto (fun q => log (D q)/(π*q)) atTop (𝓝 (-(3:ℝ)/2)) :=
    crestCutNorm_log_cost hc hR hψc hψ hsource
  have hdn : ∀ᶠ q in atTop, D q ≠ 0 := by
    filter_upwards [hd.eventually (gt_mem_nhds (by norm_num : -(3:ℝ)/2 < 0))] with q hq
    intro hz
    simp only [hz,Real.log_zero,zero_div,lt_self_iff_false] at hq
  have hs : Tendsto (fun q : ℝ => π*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  apply (Action.lateRoot_scale_iff (by norm_num : (0:ℝ)<9) hs).2
  have h := ((hweight.sub hd).const_mul 2).add (hwidth.const_mul 3)
  norm_num at h
  apply h.congr'
  filter_upwards [ha,hdn] with q hq hz
  dsimp [Action.balanceData]
  change _ = (2*log (a q/D q)+3*log (1/γ q))/(π*q)
  rw [Real.log_div hq.ne' hz]
  simp only [one_div,Real.log_inv]
  ring

end ABCFormal.PoschlSeries
