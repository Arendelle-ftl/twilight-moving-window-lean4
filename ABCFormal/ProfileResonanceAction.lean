import ABCFormal.Action
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! For a finite barrier interval, replacing the threshold energy by any
eventually nonnegative bounded resonance energy changes the forbidden action by
o(1), even if the bounded measurable profile vanishes on a set of positive measure. -/
noncomputable section
namespace ABCFormal.ProfileResonanceAction
open MeasureTheory Set Filter Real
open scoped Topology Interval

private theorem gap_bounds {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) :
    0 ≤ t - sqrt (t^2-e) ∧ t - sqrt (t^2-e) ≤ sqrt e := by
  have hh := sqrt_nonneg (t^2-e)
  have hse := sq_sqrt he
  have he' := sqrt_nonneg e
  constructor
  · rw [sub_nonneg, ← sqrt_sq ht]
    exact sqrt_le_sqrt (by linarith [sq_sqrt (sq_nonneg t)])
  · by_cases h : 0 ≤ t^2-e
    · have hr := sq_sqrt h
      nlinarith [mul_nonneg hh he', sq_nonneg (t - sqrt (t^2-e) - sqrt e),
        sq_le_sq₀ ht (add_nonneg hh he')]
    · rw [sqrt_eq_zero_of_nonpos (le_of_not_ge h),sub_zero]
      exact (sq_le_sq₀ ht he').mp (by linarith)

private theorem gap_le_div {t e : ℝ} (ht : 0<t) (he : 0≤e) (h : e≤t^2) :
    t-sqrt (t^2-e) ≤ e/t := by
  apply (le_div_iff₀ ht).2
  have h₁ := (gap_bounds ht.le he).1
  have h₂ := sq_sqrt (sub_nonneg.mpr h)
  nlinarith [mul_nonneg (sqrt_nonneg (t^2-e)) h₁]

private theorem pointwise_gap {u B : ℝ} {E : ℝ→ℝ} (hu : 0≤u)
    (hE : ∀ᶠ q in atTop, 0≤E q ∧ E q≤B) :
    Tendsto (fun q : ℝ => q*sqrt u-sqrt (q^2*u-E q)) atTop (𝓝 0) := by
  by_cases hz : u=0
  · subst u
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [hE] with q he
    simp [sqrt_eq_zero_of_nonpos (neg_nonpos.mpr he.1)]
  have hs := sqrt_pos.mpr (lt_of_le_of_ne hu (Ne.symm hz))
  let t := fun q : ℝ => q * sqrt u
  have ht : Tendsto t atTop atTop := tendsto_id.atTop_mul_const hs
  have heq (q : ℝ) : (t q)^2=q^2*u := by simp [t,mul_pow,sq_sqrt hu]
  have htop := ht.eventually_gt_atTop (0:ℝ)
  have hsq := ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp ht).eventually_ge_atTop B
  apply squeeze_zero' (g:=fun q => B/t q) _ _ (tendsto_const_nhds.div_atTop ht)
  · filter_upwards [hE,htop] with q h hq
    simpa [heq] using (gap_bounds hq.le h.1).1
  · filter_upwards [hE,htop,hsq] with q h hq hq'
    change B ≤ (t q)^2 at hq'
    rw [← heq]
    exact (gap_le_div hq h.1 (h.2.trans hq')).trans (div_le_div_of_nonneg_right h.2 hq.le)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Total forbidden action at resonance energy. Real.sqrt vanishes below zero. -/
def forbidden (μ : Measure α) (U : α → ℝ) (q E : ℝ) : ℝ :=
  ∫ x, sqrt (q^2*U x-E) ∂μ

/-- Classical threshold action per unit height. -/
def length (μ : Measure α) (U : α → ℝ) : ℝ := ∫ x, sqrt (U x) ∂μ

/-- An integrable bounded profile of positive total mass has positive optical length. -/
theorem length_pos {U : α→ℝ} {M : ℝ} (hm : AEStronglyMeasurable U μ)
    (hU : ∀ᵐ x ∂μ, 0≤U x ∧ U x≤M) (hmass : 0 < ∫ x, U x ∂μ) :
    0 < length μ U := by
  have hI : Integrable U μ := (integrable_const M).mono' hm (by
    filter_upwards [hU] with x h; simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
  have hIs : Integrable (fun x => sqrt (U x)) μ :=
    (integrable_const (sqrt M)).mono' (continuous_sqrt.comp_aestronglyMeasurable hm) (by
      filter_upwards [hU] with x h
      simpa [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] using sqrt_le_sqrt h.2)
  have hsupp := (integral_pos_iff_support_of_nonneg_ae (hU.mono fun _ h => h.1) hI).mp hmass
  apply (integral_pos_iff_support_of_nonneg (fun _ => sqrt_nonneg _) hIs).2
  apply lt_of_lt_of_le hsupp
  apply measure_mono_ae
  filter_upwards [hU] with x hx hx'
  have hne : U x ≠ 0 := hx'
  exact (sqrt_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm hne))).ne'

/-- Additive o(1) estimate, uniform in the choice of the bounded energy path. -/
theorem action_gap {U : α→ℝ} {M B : ℝ} {E : ℝ→ℝ} (hm : AEStronglyMeasurable U μ)
    (hU : ∀ᵐ x ∂μ, 0≤U x ∧ U x≤M) (hE : ∀ᶠ q in atTop, 0≤E q ∧ E q≤B) :
    Tendsto (fun q => q*length μ U - forbidden μ U q (E q)) atTop (𝓝 0) := by
  let F := fun q : ℝ => fun x : α => q*sqrt (U x)-sqrt (q^2*U x-E q)
  have hs := continuous_sqrt.comp_aestronglyMeasurable hm
  have ht (q : ℝ) : AEStronglyMeasurable (fun x => sqrt (q^2*U x-E q)) μ :=
    continuous_sqrt.comp_aestronglyMeasurable ((hm.const_mul _).sub aestronglyMeasurable_const)
  have hF (q : ℝ) : AEStronglyMeasurable (F q) μ := (hs.const_mul _).sub (ht q)
  have hi := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=F) (f:=fun _ => 0)
    (fun _ => sqrt B) (.of_forall hF) (by
      filter_upwards [hE,eventually_ge_atTop (0:ℝ)] with q he hq
      filter_upwards [hU] with x hx
      have h := gap_bounds (mul_nonneg hq (sqrt_nonneg (U x))) he.1
      rw [mul_pow,sq_sqrt hx.1] at h
      simpa [F,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2.trans (sqrt_le_sqrt he.2))
    (integrable_const _) (hU.mono fun x h => pointwise_gap h.1 hE)
  simp only [integral_zero] at hi
  apply hi.congr'
  filter_upwards [hE,eventually_ge_atTop (0:ℝ)] with q he hq
  have hI : Integrable (fun x => sqrt (U x)) μ := (integrable_const (sqrt M)).mono' hs (by
    filter_upwards [hU] with x h
    simpa [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] using sqrt_le_sqrt h.2)
  have hR : Integrable (fun x => sqrt (q^2*U x-E q)) μ :=
    (integrable_const (sqrt (q^2*M))).mono' (ht q) (by
      filter_upwards [hU] with x h
      rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
      exact sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left h.2 (sq_nonneg q)]))
  simp [F,length,forbidden,integral_sub (hI.const_mul q) hR,integral_const_mul]

/-- Converts any scaled observable, in particular the twilight root, from
the geometric action q∫√U to its action at the real resonance energy. -/
theorem scale_at_resonance {U : α→ℝ} {M B c : ℝ} {E X : ℝ→ℝ}
    (hm : AEStronglyMeasurable U μ) (hU : ∀ᵐ x ∂μ, 0≤U x ∧ U x≤M)
    (hmass : 0 < ∫ x, U x ∂μ) (hE : ∀ᶠ q in atTop, 0≤E q ∧ E q≤B)
    (hX : Tendsto (fun q => X q / (q*length μ U)) atTop (𝓝 c)) :
    Tendsto (fun q => X q / forbidden μ U q (E q)) atTop (𝓝 c) := by
  have hL := length_pos hm hU hmass
  have htop : Tendsto (fun q : ℝ => q * length μ U) atTop atTop := tendsto_id.atTop_mul_const hL
  have hΔ := (action_gap hm hU hE).div_atTop htop
  have hratio := (tendsto_const_nhds (x:=(1:ℝ))).sub hΔ
  rw [sub_zero] at hratio
  have hR : Tendsto (fun q => forbidden μ U q (E q)/(q*length μ U)) atTop (𝓝 1) := by
    apply hratio.congr'
    filter_upwards [htop.eventually_gt_atTop 0] with q hq
    change 0 < q*length μ U at hq
    change 1 - (q*length μ U - forbidden μ U q (E q))/(q*length μ U) = _
    rw [sub_div' hq.ne', one_mul]; ring
  have h := hX.div hR one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [htop.eventually_gt_atTop 0] with q hq
  exact div_div_div_cancel_right₀ (ne_of_gt hq) _ _

/-- Direct interval statement for a fully supported profile on a barrier
[a,b]. Both geometric and resonance actions are the usual interval integrals. -/
theorem interval_resonance_action {a b M B : ℝ} {U E X : ℝ→ℝ} {c : ℝ}
    (hab : a<b) (hm : AEStronglyMeasurable U (volume.restrict (Ioc a b)))
    (hU : ∀ x ∈ Ioc a b, 0≤U x ∧ U x≤M)
    (hfull : ∀ s t, a≤s → s<t → t≤b → 0 < ∫ x in s..t, U x)
    (hE : ∀ᶠ q in atTop, 0≤E q ∧ E q≤B) :
    let S := fun q : ℝ => q * ∫ x in a..b, sqrt (U x)
    let R := fun q : ℝ => ∫ x in a..b, sqrt (q^2*U x-E q)
    Tendsto S atTop atTop ∧ Tendsto (fun q => S q-R q) atTop (𝓝 0) ∧
      (Tendsto (fun q => X q/S q) atTop (𝓝 c) →
       Tendsto (fun q => X q/R q) atTop (𝓝 c)) := by
  dsimp only
  simp only [intervalIntegral.integral_of_le hab.le]
  have hU' : ∀ᵐ x ∂volume.restrict (Ioc a b), 0≤U x ∧ U x≤M :=
    (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono hU
  have hmass := hfull a b le_rfl hab le_rfl
  rw [intervalIntegral.integral_of_le hab.le] at hmass
  exact ⟨tendsto_id.atTop_mul_const (length_pos hm hU' hmass),action_gap hm hU' hE,
    scale_at_resonance hm hU' hmass hE⟩

end ABCFormal.ProfileResonanceAction
