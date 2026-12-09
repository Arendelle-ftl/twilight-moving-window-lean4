import ABCFormal.Threshold
import ABCFormal.PathwiseUniform

/-! Watson's endpoint estimate for a segment whose depth tends to zero.
The segment may depend on the barrier height and so may the integrand. -/
noncomputable section
namespace ABCFormal
open Set Filter MeasureTheory Complex
open scoped Topology

/-- Joint convergence at the moving endpoint, after the barrier-dependent
normalization, suffices when the Laplace length of the cut diverges. -/
theorem moving_finiteThreshold {A : ℕ→ℝ→ℂ} {b : ℂ} {D T : ℕ→ℝ}
    (hA : Tendsto (fun w : ℕ×ℝ => A w.1 w.2) (atTop ×ˢ 𝓝 0) (𝓝 b))
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (hDT : Tendsto (fun n => D n*T n) atTop atTop)
    (hc : ∀ᶠ n in atTop, Measurable (A n)) :
    Tendsto (fun n => (T n)^(3/2:ℝ) • finiteThreshold (A n) (D n) (T n))
      atTop (𝓝 ((Real.sqrt Real.pi/2) • b)) := by
  classical
  let G := fun n => (Icc (0:ℝ) (D n)).indicator (A n)
  let w := fun u : ℝ => Real.exp (-u)*Real.sqrt u
  have wh : Continuous w := (Real.continuous_exp.comp continuous_neg).mul Real.continuous_sqrt
  have hwi : IntegrableOn w (Ioi 0) := by
    have hw : w = Twilight.laplaceWeight 1 (1/2) := by
      funext u; simp [w,Twilight.laplaceWeight,Real.sqrt_eq_rpow]
    rw [hw]
    exact Twilight.laplaceWeight_integrable (tau:=1) (p:=1/2) (by norm_num) (by norm_num)
  have wm : (∫ u : ℝ in Ioi 0, w u)=Real.sqrt Real.pi/2 := by
    simpa [w,Twilight.laplaceWeight,Real.sqrt_eq_rpow] using Twilight.laplace_half_moment (tau:=1) (by norm_num)
  have hg : ∀ᶠ n in atTop, Measurable (G n) := hc.mono fun n hn =>
    hn.indicator measurableSet_Icc
  have hb := Metric.tendsto_nhds.mp hA 1 zero_lt_one
  obtain ⟨N,hN,S,hS,hNS⟩ := mem_prod_iff.mp hb
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
  have hB : ∀ᶠ n in atTop, ∀ s, ‖G n s‖≤1+‖b‖ := by
    filter_upwards [hN,hD.eventually_lt_const hr] with n hn hDn s
    by_cases hs : s∈Icc 0 (D n)
    · rw [show G n s=A n s from indicator_of_mem hs _]
      have hdist : dist (A n s) b<1 := hNS (a:=(n,s)) ⟨hn,hrS (by
        simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg hs.1] using hs.2.trans_lt hDn)⟩
      rw [dist_eq_norm] at hdist
      linarith [norm_le_norm_add_norm_sub' (A n s) b]
    · simp [G,hs,show 0≤1+‖b‖ by positivity]
  have hl : Tendsto (fun n => ∫ u : ℝ in Ioi 0, w u • G n (u/T n)) atTop
      (𝓝 (∫ u : ℝ in Ioi 0, w u • b)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => w u*(1+‖b‖))
    · filter_upwards [hg] with n hn
      exact (wh.measurable.smul (hn.comp (measurable_id.div_const _))).stronglyMeasurable.aestronglyMeasurable
    · filter_upwards [hB] with n hn
      exact ae_of_all _ (fun u => by
        have hw : 0≤w u := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hn _) hw)
    · exact hwi.mul_const _
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
      have hZ : Tendsto (fun n => u/T n) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
          (tendsto_inv_atTop_zero.comp hT).const_mul u
      apply tendsto_const_nhds.smul
      apply (hA.comp (tendsto_id.prodMk hZ)).congr'
      filter_upwards [hDT.eventually_ge_atTop u,hT.eventually_gt_atTop 0] with n hn ht
      exact (indicator_of_mem (show u/T n∈Icc 0 (D n) from
        ⟨div_nonneg (le_of_lt hu) ht.le,(div_le_iff₀ ht).mpr hn⟩) _).symm
  rw [integral_smul_const,wm] at hl
  apply hl.congr'
  filter_upwards [hT.eventually_gt_atTop 0] with n ht
  rw [← laplaceThreshold_rescale (G n) ht]
  congr 1
  unfold laplaceThreshold finiteThreshold G
  rw [← indicator_smul,setIntegral_indicator measurableSet_Icc]
  have heq : Ioi (0:ℝ) ∩ Icc 0 (D n) = Ioc 0 (D n) := by
    ext s
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.le,h.2⟩⟩
  rw [heq]

end ABCFormal
