import Twilight.HalfLineOperator
import Mathlib.MeasureTheory.Integral.Prod

/-! A half-line Schur estimate, with a uniform bound on the row integrals
of the symmetric positive exponential majorant. -/
noncomputable section
namespace ABCFormal.PaperSchur
open MeasureTheory Filter Set Twilight
open scoped ENNReal Topology

private theorem norm_sq_integral (u : HalfLineSpace) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 ∂halfLineMeasure := by
  have hi : @inner ℂ HalfLineSpace _ u u = ((∫ x, ‖u x‖^2 ∂halfLineMeasure : ℝ):ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    rw [RCLike.inner_apply']
    exact (Complex.normSq_eq_norm_sq (u x) ▸ Complex.normSq_eq_conj_mul_self).symm
  rw [norm_sq_eq_re_inner (𝕜:=ℂ), hi]
  rfl

set_option maxHeartbeats 1600000 in
theorem norm_le {k C M : ℝ} (hk : 0<k) (hC : 0<C) (hM : 0<M)
    (row : ∀ x : ℝ, Integrable (fun y : ℝ => Real.exp (-k*|x-y|)) halfLineMeasure ∧
      (∫ y, Real.exp (-k*|x-y|) ∂halfLineMeasure) ≤ M)
    {K : ℝ→ℝ→ℂ} (hK : ∀ x y : ℝ, 0≤x → 0≤y → ‖K x y‖≤C*Real.exp (-k*|x-y|))
    {f : ℝ→ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (u : HalfLineSpace)
    (hu : (u : ℝ→ℂ) =ᵐ[halfLineMeasure] fun x => ∫ y, K x y*f y ∂halfLineMeasure) :
    ‖u‖ ≤ (C*M)*‖(hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) hc).toLp f‖ := by
  let μ := halfLineMeasure
  let W := fun x y : ℝ => Real.exp (-k*|x-y|)
  let a := fun y : ℝ => ‖f y‖
  let B := fun x y : ℝ => W x y*(a y)^2
  have wpos (x y) : 0≤W x y := (Real.exp_pos _).le
  have wle (x y) : W x y≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (abs_nonneg _))
  have ws (x y) : W x y = W y x := by dsimp only [W]; rw [abs_sub_comm]
  have apos (y) : 0≤a y := norm_nonneg _
  have bpos (x y) : 0≤B x y := mul_nonneg (wpos ..) (sq_nonneg _)
  have ca : Continuous a := hf.norm
  have cw : Continuous (Function.uncurry W) := Real.continuous_exp.comp
    (continuous_const.mul ((continuous_fst.sub continuous_snd).abs))
  have cb : Continuous (Function.uncurry B) := cw.mul ((ca.comp continuous_snd).pow 2)
  let f2 := hf.memLp_of_hasCompactSupport (μ:=μ) (p:=2) hc
  have ai : Integrable a μ := (hf.integrable_of_hasCompactSupport hc).norm
  have qi : Integrable (fun y => (a y)^2) μ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp f2
  have column (y : ℝ) : (∫ x, B x y ∂μ) ≤ M*(a y)^2 := by
    dsimp only [B]; rw [integral_mul_const]
    simp_rw [ws _ y]
    exact mul_le_mul_of_nonneg_right (row y).2 (sq_nonneg _)
  have bi : Integrable (Function.uncurry B) (μ.prod μ) := by
    apply (integrable_prod_iff' cb.aestronglyMeasurable).mpr
    constructor
    · apply Eventually.of_forall; intro y
      change Integrable (fun x => W x y*(a y)^2) μ
      simp_rw [ws _ y]; exact (row y).1.mul_const _
    · apply (qi.const_mul M).mono' (cb.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
      apply Eventually.of_forall; intro y
      change ‖∫ x, ‖B x y‖ ∂μ‖ ≤ M*(a y)^2
      simp_rw [Real.norm_of_nonneg (bpos _ y)]
      rw [Real.norm_of_nonneg (integral_nonneg (fun x => bpos x y))]; exact column y
  have intP : (∫ x, ∫ y, B x y ∂μ ∂μ) ≤ M*∫ y, (a y)^2 ∂μ := by
    rw [integral_integral_swap bi,←integral_const_mul]
    exact integral_mono_ae bi.integral_prod_right (qi.const_mul M) (Eventually.of_forall column)
  have aeplus : ∀ᵐ x ∂μ, x∈Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have point : ∀ᵐ x ∂μ, ‖u x‖^2 ≤ (C^2*M)*(∫ y, B x y ∂μ) := by
    filter_upwards [hu,aeplus] with x hx hxpos
    let w := W x
    have wi : Integrable w μ := (row x).1
    have cwx : Continuous w := Real.continuous_exp.comp (continuous_const.mul ((continuous_const.sub continuous_id).abs))
    have wni : Integrable (fun y => w y*a y) μ := ai.mono' (cwx.mul ca).aestronglyMeasurable <|
      Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (wpos ..) (apos ..))]
        exact mul_le_of_le_one_left (apos _) (wle ..)
    have wqi : Integrable (B x) μ := qi.mono' (cwx.mul (ca.pow 2)).aestronglyMeasurable <|
      Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (bpos ..)]
        exact mul_le_of_le_one_left (sq_nonneg _) (wle ..)
    let T := ∫ y, w y*a y ∂μ
    let P := ∫ y, B x y ∂μ
    let theta := T/M
    have hvar : 0 ≤ P - (2*theta)*T+theta^2*(∫ y, w y ∂μ) := by
      have hi1 : Integrable (fun y => B x y-(2*theta)*(w y*a y)) μ := wqi.sub (wni.const_mul (2*theta))
      dsimp only [T,P]
      rw [←integral_const_mul,←integral_const_mul,← integral_sub wqi (wni.const_mul _),
        ←integral_add hi1 (wi.const_mul (theta^2))]
      apply integral_nonneg; intro y
      change 0 ≤ w y*(a y)^2 - (2*theta)*(w y*a y) + theta^2*w y
      nlinarith only [mul_nonneg (show 0≤w y from wpos x y) (sq_nonneg (a y-theta))]
    have hin : 0 ≤ P - (2*theta)*T+theta^2*M := hvar.trans <| add_le_add_right
      (mul_le_mul_of_nonneg_left (row x).2 (sq_nonneg theta)) _
    have he : theta*M=T := div_mul_cancel₀ _ hM.ne'
    have cs : T^2 ≤ M*P := by
      nlinarith only [mul_nonneg hM.le hin, congrArg (fun z : ℝ => z*T) he, congrArg (fun z : ℝ => z^2) he]
    have ht : ‖u x‖ ≤ C*T := by
      rw [hx]; apply (norm_integral_le_integral_norm _).trans
      dsimp only [T]; rw [←integral_const_mul]
      apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _)) (wni.const_mul C)
      filter_upwards [aeplus] with y hy
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hK x y hxpos.le hy.le) (norm_nonneg _)).trans_eq (mul_assoc ..)
    calc
      ‖u x‖^2 ≤ (C*T)^2 := by exact pow_le_pow_left₀ (norm_nonneg _) ht 2
      _ = C^2*T^2 := mul_pow ..
      _ ≤ C^2*(M*P) := mul_le_mul_of_nonneg_left cs (sq_nonneg _)
      _ = _ := by dsimp only [P]; ring
  have us := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have total := integral_mono_ae us (bi.integral_prod_left.const_mul (C^2*M)) point
  rw [integral_const_mul,←norm_sq_integral] at total
  have feq : (∫ y, (a y)^2 ∂μ) = ‖f2.toLp f‖^2 := by
    rw [norm_sq_integral]; apply integral_congr_ae
    filter_upwards [f2.coeFn_toLp] with y hy; simp only [hy,a]
  have ht := total.trans <| mul_le_mul_of_nonneg_left intP (mul_nonneg (sq_nonneg C) hM.le)
  rw [feq] at ht
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hC.le hM.le) (norm_nonneg _))).mp (by nlinarith only [ht])

end ABCFormal.PaperSchur
