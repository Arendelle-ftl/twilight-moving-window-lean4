import ABCFormal.CapWave

/-! Physical outgoing overlap of the full capped square ground state. The
two exterior integrals converge at the moving first pole and vanish in the
raising-height limit at fixed width. -/
noncomputable section
namespace ABCFormal.CapWave
open Set Filter MeasureTheory Twilight ABCFormal.OffsetBranch ABCFormal.OffsetResidue ABCFormal.OffsetResult
open scoped Topology

def capHeight (s b : ℝ) : ℝ := Real.sqrt (b^2-s^2)
def capK (s b : ℝ) : ℝ := barrierMomentum (capHeight s b) (asymptoticReferenceRoot (capHeight s b))
def capA (s b : ℝ) : ℝ := asymptoticReferenceRoot (capHeight s b)

def outsideAt (s L a Kc : ℝ) (v : BarrierParameters) : ℂ :=
  outsideOverlap v.1.1 (scaledBarrierRoot v.1.1 v.2) v.2 (exterior s v.2) L a Kc

/-- Overlap with the normalized outgoing wave, evaluated at a Dirichlet
pole. The well contribution is obtained from outWave_origin_basis. -/
def totalAtPole (s L a Kc : ℝ) (v : BarrierParameters) : ℂ :=
  waveSin s L v * twoSines v.2 a + outsideAt s L a Kc v

/-- Normalized signed energy residue obtained by projecting both slots of the
rank-one Green residue onto the entire cap. -/
def cappedResidue (s L b : ℝ) (k : ℂ) : ℂ :=
  let v := parameters s L b k
  (-2:ℂ)*(totalAtPole s L (capA s b) (capK s b) v)^2 /
    (derivativeK s L v * waveSin s L v * (capNormSq (capA s b) (capK s b):ℂ))

theorem cap_parameters_limit (s : ℝ) :
    Tendsto (capA s) atTop (𝓝 Real.pi) ∧ Tendsto (capK s) atTop atTop := by
  have hq := physical_height_tendsto s
  refine ⟨tendsto_asymptoticReferenceRoot.comp hq, ?_⟩
  have h : Tendsto (fun q : ℝ => barrierMomentum q (asymptoticReferenceRoot q)) atTop atTop := by
    apply (Tendsto.pos_mul_atTop (by norm_num : (0:ℝ)<1) tendsto_barrierMomentum_reference_ratio tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hb
    exact div_mul_cancel₀ _ hb.ne'
  exact h.comp hq

theorem capNormSq_limit (s : ℝ) :
    Tendsto (fun b:ℝ => capNormSq (capA s b) (capK s b)) atTop (𝓝 (1/2)) := by
  obtain ⟨ha,hK⟩ := cap_parameters_limit s
  have hfun : Continuous (fun a : ℝ => ∫ x : ℝ in (0)..1, Real.sin (a*x)^2) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hπ : (∫ x : ℝ in (0)..1, Real.sin (Real.pi*x)^2) = 1/2 := by
    simpa [modeFrequency] using integral_sineMode_sq 0
  have h1 := (hfun.tendsto Real.pi).comp ha
  change Tendsto _ _ (𝓝 (∫ x : ℝ in (0)..1, Real.sin (Real.pi*x)^2)) at h1
  rw [hπ] at h1
  have h2 := ((Real.continuous_sin.continuousAt.tendsto.comp ha).pow 2).div_atTop
    (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2) hK)
  have H := h1.add h2
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [hK.eventually_gt_atTop 0] with b hb
  exact (capNormSq_eq _ hb).symm

theorem physical_outside_vanish {s L : ℝ} (hL : 0<L) {k : ℝ→ℂ}
    (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ))) :
    Tendsto (fun b:ℝ => outsideAt s L (capA s b) (capK s b) (parameters s L b (k b))) atTop (𝓝 0) := by
  let σ := fun b : ℝ => 1/((capHeight s b:ℝ):ℂ)
  let r := fun b : ℝ => scaledBarrierRoot (σ b) (k b)
  let p := fun b : ℝ => exterior s (k b)
  have hq := physical_height_tendsto s
  have hs : Tendsto σ atTop (𝓝 0) :=
    (show Tendsto (fun b : ℝ => 1/(b:ℂ)) atTop (𝓝 0) from Twilight.tendsto_complex_inv_height).comp hq
  have hr : Tendsto r atTop (𝓝 1) := by
    have H := ((tendsto_const_nhds (x:=(1:ℂ))).sub ((hs.mul hk).pow 2))
    have hbase : 1-((0:ℂ)*(Real.pi:ℂ))^2 = 1 := by simp
    rw [hbase] at H
    simpa only [r,scaledBarrierRoot,Complex.one_cpow,Function.comp_def] using
      (Complex.continuousAt_cpow_const_of_re_pos (z:=(1:ℂ)) (w:=(1/2:ℂ)) (by norm_num)
        (by norm_num)).tendsto.comp H
  have hsl := first_slit s
  have han : AnalyticAt ℂ (exterior s) (Real.pi:ℂ) :=
    ((analyticAt_id.pow 2).add analyticAt_const).cpow analyticAt_const hsl
  have hp : Tendsto p atTop (𝓝 (exterior s (Real.pi:ℂ))) := han.continuousAt.tendsto.comp hk
  have hsmall : Tendsto (fun b : ℝ => p b/(r b/σ b)) atTop (𝓝 0) := by
    have H := (hp.mul hs).div hr one_ne_zero
    simpa only [Pi.div_def,mul_zero,zero_div,div_div_eq_mul_div] using H
  have hpre := ((hs.mul hr).mul hk).norm
  simp only [zero_mul,norm_zero] at hpre
  have H := ((hpre.mul ((tendsto_const_nhds (x:=(2:ℝ))).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add hsmall.norm)))).mul_const (L+1)
  simp only [zero_mul] at H
  have hden := (cap_parameters_limit s).2.atTop_add (Complex.continuous_im.continuousAt.tendsto.comp hp)
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp hr
  have hre : ∀ᶠ b in atTop, 0≤(r b/σ b).re := by
    filter_upwards [hq.eventually_gt_atTop 0,hreal.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<(1:ℂ).re))] with b hb hbr
    change 0≤(r b/(1/(capHeight s b:ℂ))).re
    rw [one_div,div_inv_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg (le_of_lt hbr) (le_of_lt hb)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ H
  filter_upwards [(cap_parameters_limit s).2.eventually_ge_atTop 0,hden.eventually_ge_atTop 1,hre] with b hK hd hrr
  exact outsideOverlap_bound hL.le hK hrr hd

theorem capped_residue_limit {s L : ℝ} (hL : 0<L) {k : ℝ→ℂ} (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ))) :
    Tendsto (fun b : ℝ => cappedResidue s L b (k b)) atTop (𝓝 1) := by
  let v := fun b : ℝ => parameters s L b (k b)
  have hv : Tendsto v atTop (𝓝 (modeReference (Real.pi:ℂ))) :=
    ((physical_parameters_tendsto hL).comp (physical_height_tendsto s)).prodMk_nhds hk
  have hH := (waveSin_continuous (L:=(L:ℂ)) (first_slit s)).tendsto.comp hv
  simp only [waveSin_base,Complex.cos_pi,neg_neg] at hH
  have hD := (derivativeK_continuous (L:=(L:ℂ)) (first_slit s)).tendsto.comp hv
  rw [derivativeK_base (first_slit s),Complex.cos_pi] at hD
  have ha := Complex.continuous_ofReal.continuousAt.tendsto.comp (cap_parameters_limit s).1
  have ht := twoSines_continuous.continuousAt.tendsto.comp (hk.prodMk_nhds ha)
  change Tendsto (fun b => twoSines (k b) (capA s b)) atTop (𝓝 (twoSines Real.pi Real.pi)) at ht
  rw [twoSines_pi] at ht
  have hi := (hH.mul ht).add (physical_outside_vanish (s:=s) hL hk)
  have hn := Complex.continuous_ofReal.continuousAt.tendsto.comp (capNormSq_limit s)
  have H := ((tendsto_const_nhds (x:=(-2:ℂ))).mul (hi.pow 2)).div ((hD.mul hH).mul hn)
    (by norm_num)
  have hz : (-2:ℂ)*(1*(1/2)+0)^2/(-1*1*((1/2:ℝ):ℂ)) = 1 := by norm_num
  rw [hz] at H
  simpa only [cappedResidue, totalAtPole, v, Pi.div_def, Function.comp_def] using! H

end ABCFormal.CapWave
