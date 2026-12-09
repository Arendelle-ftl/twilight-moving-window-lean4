import ABCFormal.GlobalIVP
import ABCFormal.ParameterIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Entire energy transfer for every continuous real potential. Picard
iteration provides the solution itself as well as the locally uniform
factorial majorant in the complex energy and the spatial coordinate. -/
noncomputable section
namespace ABCFormal
open Set Complex Filter MeasureTheory
open scoped Topology Interval NNReal

private def transferSystem (V : ℝ → ℝ) (z : ℂ) (x : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (((V x:ℂ)-z) • ContinuousLinearMap.fst ℝ ℂ ℂ)

private theorem system_cont {V : ℝ→ℝ} (hV : Continuous V) (z : ℂ) (f : ℝ → ℂ × ℂ) (hf : Continuous f) :
    Continuous (fun x => transferSystem V z x (f x)) :=
  hf.snd.prodMk (((Complex.continuous_ofReal.comp hV).sub continuous_const).mul hf.fst)

private theorem system_uniform {V : ℝ→ℝ} (hV : Continuous V) (R B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ B → ∀ x : ℝ, |x| ≤ R → ∀ a : ℂ × ℂ,
      ‖transferSystem V z x a‖ ≤ K*‖a‖ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-R) R) hV.continuousOn
  let K := max 1 (M+B)
  have hK : 1 ≤ K := le_max_left .. 
  refine ⟨K,zero_le_one.trans hK,?_⟩
  intro z hz x hx a
  change max ‖a.2‖ ‖((V x:ℂ)-z)*a.1‖ ≤ _
  apply max_le 
  · exact (norm_snd_le a).trans (le_mul_of_one_le_left (norm_nonneg _) hK)
  · have hadd := add_le_add (hM x (abs_le.mp hx)) hz
    rw [norm_mul]
    apply mul_le_mul _ (norm_fst_le a) (norm_nonneg _) (zero_le_one.trans hK)
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real]
    exact hadd.trans (le_max_right ..)

private theorem system_bounds {V : ℝ→ℝ} (hV : Continuous V) (z : ℂ) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |x| ≤ R → ∀ a, ‖transferSystem V z x a‖ ≤ K*‖a‖ := by
  obtain ⟨K,hK,h⟩ := system_uniform hV R ‖z‖
  exact ⟨K,hK,h z le_rfl⟩

/-- Cauchy data propagated a distance x from the left endpoint at energy z. -/
def initialTransfer (V : ℝ → ℝ) (u₀ : ℂ × ℂ) (z : ℂ) (x : ℝ) : ℂ × ℂ :=
  ∑' n : ℕ, picardTerm (transferSystem V z) u₀ n x

def regularTransfer (V : ℝ → ℝ) := initialTransfer V (0,1)

theorem initialTransfer_zero {V : ℝ→ℝ} (hV : Continuous V) (u₀ : ℂ × ℂ) (z : ℂ) :
    initialTransfer V u₀ z 0 = u₀ :=
  (picard_evolution_local _ u₀ (system_cont hV z) (system_bounds hV z)).1.1

theorem initialTransfer_derivative {V : ℝ→ℝ} (hV : Continuous V) (u₀ : ℂ × ℂ) (z : ℂ) (x : ℝ) :
    HasDerivAt (initialTransfer V u₀ z)
      ((initialTransfer V u₀ z x).2, ((V x:ℂ)-z)*(initialTransfer V u₀ z x).1) x :=
  (picard_evolution_local _ u₀ (system_cont hV z) (system_bounds hV z)).1.2 x

private abbrev P (V : ℝ→ℝ) (u₀ : ℂ × ℂ) (n : ℕ) (z : ℂ) (x : ℝ) :=
  picardTerm (transferSystem V z) u₀ n x

private theorem P_continuous {V : ℝ→ℝ} (hV : Continuous V) (u₀ : ℂ × ℂ) (n : ℕ) :
    Continuous (fun t : ℂ × ℝ => P V u₀ n t.1 t.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    let f := fun z x => transferSystem V z x (P V u₀ n z x)
    have hc : Continuous f.uncurry :=
      ih.snd.prodMk ((((Complex.continuous_ofReal.comp hV).comp continuous_snd).sub continuous_fst).mul ih.fst)
    exact intervalIntegral.continuous_parametric_primitive_of_continuous hc

private theorem P_major {V : ℝ→ℝ} (hV : Continuous V) (u₀ : ℂ × ℂ) {R : ℝ} (_hR : 0 ≤ R) (B : ℝ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n z x, ‖z‖ ≤ B → |x| ≤ R → ‖P V u₀ n z x‖ ≤ b n := by
  obtain ⟨K,hK,hbound⟩ := system_uniform hV R B
  refine ⟨fun n : ℕ => ‖u₀‖*((K*R)^n/(n.factorial:ℝ)),
    (Real.summable_pow_div_factorial _).mul_left _,?_⟩
  intro n z x hz hx
  have h := (picard_evolution_local _ u₀ (system_cont hV z) (system_bounds hV z)).2
    hK (hbound z hz) n x hx
  apply h.trans
  dsimp only
  rw [mul_pow,mul_div_assoc',← mul_assoc]
  gcongr

theorem initialTransfer_continuous {V : ℝ→ℝ} (hV : Continuous V) (u₀ : ℂ × ℂ) :
    Continuous (fun t : ℂ × ℝ => initialTransfer V u₀ t.1 t.2) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let R := |t.2|+1
  let B := ‖t.1‖+1
  obtain ⟨b,hb,hh⟩ := P_major hV u₀ (by dsimp [R]; positivity : 0 ≤ R) B
  let S := {u : ℂ × ℝ | ‖u.1‖ ≤ B ∧ |u.2| ≤ R}
  have hs : S ∈ 𝓝 t :=
    ((continuous_fst.norm.continuousAt (x:=t)).eventually_le_const (show ‖t.1‖ < B by dsimp [B]; linarith)).and
    (((_root_.continuous_abs.comp continuous_snd).continuousAt (x:=t)).eventually_le_const
      (show |t.2| < R by dsimp [R]; linarith))
  have hsum : ContinuousOn (fun u : ℂ × ℝ => initialTransfer V u₀ u.1 u.2) S :=
    continuousOn_tsum (fun n => (P_continuous hV u₀ n).continuousOn) hb (fun n t ht => hh n _ _ ht.1 ht.2)
  exact hsum.continuousAt hs

theorem analytic_integral_positive {f : ℂ → ℝ → ℂ} (hc : Continuous f.uncurry)
    (ha : ∀ t z, AnalyticAt ℂ (fun w => f w t) z) (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    AnalyticAt ℂ (fun q => ∫ t : ℝ in (0:ℝ)..x, f q t) z := by
  have h := analytic_parameter_integral (r:=(1:ℝ≥0)) (by norm_num) hx
    (f:=fun p t => f (z+p) t)
    (hc.comp ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
    (fun t p _ => ((ha t (z+p)).comp (analyticAt_const.add analyticAt_id)).differentiableAt)
  have h' : AnalyticAt ℂ (fun p => ∫ t : ℝ in (0:ℝ)..x, f (z+p) t) (z-z) := by simpa using h
  apply (h'.comp (f:=fun w : ℂ => w-z) (analyticAt_id.sub analyticAt_const)).congr
  filter_upwards with q
  simp

private theorem analytic_integral_all {f : ℂ → ℝ → ℂ} (hc : Continuous f.uncurry)
    (ha : ∀ t z, AnalyticAt ℂ (fun w => f w t) z) (z : ℂ) (x : ℝ) :
    AnalyticAt ℂ (fun q => ∫ t : ℝ in (0:ℝ)..x, f q t) z := by
  rcases le_total 0 x with hx|hx
  · exact analytic_integral_positive hc ha z hx
  have hc' : Continuous (fun t : ℂ × ℝ => f t.1 (-t.2)) := hc.comp (continuous_fst.prodMk continuous_snd.neg)
  have h := analytic_integral_positive (f:=fun q t => f q (-t)) hc' (fun t => ha (-t)) z (neg_nonneg.mpr hx)
  apply h.neg.congr
  filter_upwards with q
  change -(∫ t : ℝ in (0:ℝ)..(-x), f q (-t)) = _
  rw [intervalIntegral.integral_comp_neg,neg_neg,neg_zero,intervalIntegral.integral_symm]
  simp

private theorem P_analytic {V : ℝ→ℝ} (hV : Continuous V) (u₀ : ℂ × ℂ) (n : ℕ) (x : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun k => P V u₀ n k x) z := by
  induction n generalizing x z with
  | zero => exact analyticAt_const
  | succ n ih =>
    let f := fun k t => transferSystem V k t (P V u₀ n k t)
    have hP := P_continuous hV u₀ n
    have hc : Continuous f.uncurry :=
      hP.snd.prodMk ((((Complex.continuous_ofReal.comp hV).comp continuous_snd).sub continuous_fst).mul hP.fst)
    have ha₁ (t : ℝ) (k : ℂ) : AnalyticAt ℂ (fun q => (f q t).1) k :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _ |>.comp (ih t k)
    have ha₂ (t : ℝ) (k : ℂ) : AnalyticAt ℂ (fun q => (f q t).2) k :=
      (analyticAt_const.sub analyticAt_id).mul (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (ih t k))
    have hf := (analytic_integral_all (f:=fun k t => (f k t).1) hc.fst ha₁ z x).prod
      (analytic_integral_all (f:=fun k t => (f k t).2) hc.snd ha₂ z x)
    apply hf.congr
    filter_upwards with q
    have hint := (hc.comp (continuous_const (y:=q) |>.prodMk continuous_id)).intervalIntegrable (μ:=volume) 0 x
    exact Prod.ext ((ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hint)
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hint)

/-- Entire analyticity of the propagated Cauchy data at every spatial coordinate. -/
theorem initialTransfer_analytic {V : ℝ→ℝ} (hV : Continuous V) (u₀ : ℂ × ℂ) (z : ℂ) (x : ℝ) :
    AnalyticAt ℂ (fun k => initialTransfer V u₀ k x) z := by
  obtain ⟨b,hb,hm⟩ := P_major hV u₀ (abs_nonneg x) (‖z‖+1)
  have hd : DifferentiableOn ℂ (fun k => initialTransfer V u₀ k x) (Metric.ball z 1) := by
    apply Complex.differentiableOn_tsum_of_summable_norm hb
      (fun n k _ => (P_analytic hV u₀ n x k).differentiableAt.differentiableWithinAt) Metric.isOpen_ball
    intro n k hk
    have hk' := Metric.mem_ball.mp hk
    have hnorm : ‖k‖ ≤ ‖z‖+1 := by linarith [norm_sub_norm_le k z,dist_eq_norm k z]
    exact hm n k x hnorm le_rfl
  exact hd.analyticAt (Metric.ball_mem_nhds _ (by norm_num))

theorem regularTransfer_zero {V : ℝ→ℝ} (hV : Continuous V) (z : ℂ) : regularTransfer V z 0 = (0,1) :=
  initialTransfer_zero hV _ z
theorem regularTransfer_derivative {V : ℝ→ℝ} (hV : Continuous V) (z : ℂ) (x : ℝ) :
    HasDerivAt (regularTransfer V z) ((regularTransfer V z x).2,((V x:ℂ)-z)*(regularTransfer V z x).1) x :=
  initialTransfer_derivative hV _ z x
theorem regularTransfer_analytic {V : ℝ→ℝ} (hV : Continuous V) (z : ℂ) {x : ℝ} (_hx : 0 ≤ x) :
    AnalyticAt ℂ (fun k => regularTransfer V k x) z := initialTransfer_analytic hV _ z x
theorem regularTransfer_continuous {V : ℝ→ℝ} (hV : Continuous V) :
    Continuous (fun t : ℂ × ℝ => regularTransfer V t.1 t.2) := initialTransfer_continuous hV _

end ABCFormal
