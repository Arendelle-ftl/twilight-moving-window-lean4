import ABCFormal.OffsetResidue

/-! The boxed-ground survival residue, computed directly from the iterated
well integrals of the physical ordered Green kernel. -/
noncomputable section
namespace ABCFormal.OffsetResidue
open Filter Twilight ABCFormal.OffsetBranch
open scoped Topology

private def box (f : ℝ × ℝ → ℂ) : ℂ :=
  ∫ x : ℝ in (0)..1, ∫ y : ℝ in (0)..1, f (x,y)

private theorem box_linear (c d : ℂ) {f g : ℝ × ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    box (fun z => c*f z+d*g z) = c*box f +d*box g := by
  have hex (x : ℝ) : (∫ y : ℝ in (0)..1, c*f (x,y)+d*g (x,y)) =
      c*(∫ y : ℝ in (0)..1, f (x,y))+d*(∫ y : ℝ in (0)..1,g (x,y)) := by
    have hc : Continuous (fun y : ℝ => c*f (x,y)) :=
      continuous_const.mul (hf.comp (continuous_const.prodMk continuous_id))
    have hd : Continuous (fun y : ℝ => d*g (x,y)) :=
      continuous_const.mul (hg.comp (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_add (hc.intervalIntegrable ..) (hd.intervalIntegrable ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hf' : Continuous (fun x : ℝ => ∫ y : ℝ in (0)..1, f (x,y)) :=
    by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      exact hf
  have hg' : Continuous (fun x : ℝ => ∫ y : ℝ in (0)..1, g (x,y)) :=
    by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      exact hg
  simp only [box, hex]
  have hcf : Continuous (fun x : ℝ => c * ∫ y : ℝ in (0)..1, f (x,y)) := continuous_const.mul hf'
  have hdg : Continuous (fun x : ℝ => d * ∫ y : ℝ in (0)..1, g (x,y)) := continuous_const.mul hg'
  rw [intervalIntegral.integral_add (hcf.intervalIntegrable ..) (hdg.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private def cosKernel (k : ℂ) (z : ℝ × ℝ) : ℂ :=
  sineModeFunction 0 z.1 * sineModeFunction 0 z.2 *
    Complex.sin (k*(min z.1 z.2:ℝ)) * Complex.cos (k*(max z.1 z.2:ℝ))

private def rankKernel (k : ℂ) (z : ℝ × ℝ) : ℂ :=
  (Complex.sin (k*z.1)*sineModeFunction 0 z.1)*(Complex.sin (k*z.2)*sineModeFunction 0 z.2)

private def cosProjection (k : ℂ) : ℂ := box (cosKernel k)

private theorem cosProjection_continuous : Continuous cosProjection := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  dsimp [cosKernel,sineModeFunction]
  fun_prop

private theorem rank_projection (k : ℂ) : box (rankKernel k) = (firstOverlap k)^2 := by
  simp only [box,rankKernel,intervalIntegral.integral_const_mul,firstOverlap,pow_two]
  rw [intervalIntegral.integral_mul_const]

/-- Actual Green matrix element in the state √2 sin(πx), integrated on both
well coordinates. Symmetry orders the regular and outgoing spatial arguments. -/
def projectedGreen (s L : ℂ) (u : ℂ × ℂ) (k : ℂ) : ℂ :=
  2 * box (fun z => sineModeFunction 0 z.1*sineModeFunction 0 z.2*
    matchedGreen s L u (min z.1 z.2:ℝ) (max z.1 z.2:ℝ) k)

theorem projectedGreen_eq {s L k : ℂ} (u : ℂ × ℂ) (hk : k ≠ 0) :
    projectedGreen s L u k =
      2 * (scaledOffset s L (u,k)*cosProjection k +
        waveSin s L (u,k)*(firstOverlap k)^2)/(k*scaledOffset s L (u,k)) := by
  let F := scaledOffset s L (u,k)
  let H := waveSin s L (u,k)
  have he : (fun z : ℝ × ℝ => sineModeFunction 0 z.1*sineModeFunction 0 z.2*
      matchedGreen s L u (min z.1 z.2:ℝ) (max z.1 z.2:ℝ) k) =
      fun z : ℝ × ℝ => (F/(k*F))*cosKernel k z + (H/(k*F))*rankKernel k z := by
    funext z
    have hsin : Complex.sin (k*(min z.1 z.2:ℝ))*Complex.sin (k*(max z.1 z.2:ℝ)) =
        Complex.sin (k*z.1)*Complex.sin (k*z.2) := by
      rcases le_total z.1 z.2 with h|h
      · rw [min_eq_left h,max_eq_right h]
      · rw [min_eq_right h,max_eq_left h,mul_comm]
    simp only [matchedGreen,outWave_origin_basis,wellRegular,ite_eq_right hk,cosKernel,rankKernel]
    change _ * (Complex.sin _ / k * (F * _ + H * _) / F) = _
    by_cases hf : F=0
    · simp [hf]
    field_simp [hk,hf]
    linear_combination (sineModeFunction 0 z.1 * sineModeFunction 0 z.2 * H)*hsin
  have hcos : Continuous (cosKernel k) := by unfold cosKernel sineModeFunction; fun_prop
  have hrank : Continuous (rankKernel k) := by unfold rankKernel sineModeFunction; fun_prop
  rw [projectedGreen,he,box_linear _ _ hcos hrank,rank_projection]
  change 2*(F/(k*F)*cosProjection k+H/(k*F)*(firstOverlap k)^2) =
    2*(F*cosProjection k+H*(firstOverlap k)^2)/(k*F)
  ring

private theorem projected_slope_ratio (u k F A c : ℂ) (hk : k ≠ 0) (_hu : k-u ≠ 0) :
    (-(u+k)*c*A)/(k*(F/(k-u))) = (u^2-k^2)*(c*A/(k*F)) := by
  by_cases hF : F = 0
  · simp [hF]
  field_simp [hk,_hu,hF]; ring

private theorem projected_pole_value (u H D O : ℂ) (hu : u ≠ 0) (hD : D ≠ 0) :
    -(u+u)*2*(H*O^2)/(u*D) = 2*(-2*H/D)*O^2 := by
  field_simp [hu,hD]; ring

theorem residue_of_slope (F R G : ℂ → ℂ) (u D c : ℂ) (hu : u ≠ 0) (hD : D ≠ 0)
    (hz : F u = 0) (hd : HasDerivAt F D u) (hr : ContinuousAt R u)
    (hG : ∀ k : ℂ, k ≠ 0 → G k = c*R k/(k*F k)) :
    Tendsto (fun k : ℂ => (u^2-k^2)*G k) (𝓝[≠] u) (𝓝 (-(u+u)*c*R u/(u*D))) := by
  have hi : Tendsto (fun k : ℂ => k) (𝓝[≠] u) (𝓝 u) := nhdsWithin_le_nhds
  have hs : Tendsto (slope F u) (𝓝[≠] u) (𝓝 D) := hasDerivAt_iff_tendsto_slope.mp hd
  have hr' : Tendsto R (𝓝[≠] u) (𝓝 (R u)) := hr.continuousWithinAt.tendsto
  have hn := (((hi.const_add u).neg.mul_const c).mul hr')
  have H := hn.div (hi.mul hs) (mul_ne_zero hu hD)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin, (continuousAt_id.eventually_ne hu).filter_mono nhdsWithin_le_nhds]
    with k hku hk
  change k ≠ 0 at hk
  change (-(u+k)*c*R k)/(k*slope F u k) = (u^2-k^2)*G k
  rw [slope_def_field, hz, sub_zero, hG k hk]
  exact projected_slope_ratio u k (F k) (R k) c hk (sub_ne_zero.mpr hku)

theorem waveSin_cut_continuous (s L : ℂ) (v : BarrierParameters)
    (ha : ContinuousAt (waveA s L) v) (hb : ContinuousAt (waveB s L) v) :
    ContinuousAt (fun k : ℂ => waveSin s L (v.1,k)) v.2 := by
  have he : ContinuousAt (fun k : ℂ => (v.1,k)) v.2 := continuousAt_const.prodMk continuousAt_id
  have hA := ContinuousAt.comp' (g:=waveA s L) (f:=fun k : ℂ => (v.1,k)) ha he
  have hB := ContinuousAt.comp' (g:=waveB s L) (f:=fun k : ℂ => (v.1,k)) hb he
  simpa only [waveSin,Pi.mul_def,Pi.sub_def] using!
    (hA.mul Complex.continuous_sin.continuousAt).sub (hB.mul Complex.continuous_cos.continuousAt)

private theorem projected_residue_at_zero (s : ℝ) (L : ℂ) (v : BarrierParameters)
    (ha : AnalyticAt ℂ (waveA s L) v) (hb : AnalyticAt ℂ (waveB s L) v)
    (hd : derivativeK s L v ≠ 0) (hk : v.2 ≠ 0) (hF : AnalyticAt ℂ (scaledOffset s L) v)
    (hz : scaledOffset s L v = 0) :
    Tendsto (fun k : ℂ => (v.2^2-k^2)*projectedGreen s L v.1 k)
      (𝓝[≠] v.2) (𝓝 (groundPole s L v)) := by
  let F := fun k : ℂ => scaledOffset s L (v.1,k)
  let H := fun k : ℂ => waveSin s L (v.1,k)
  let R := fun k : ℂ => F k*cosProjection k + H k*(firstOverlap k)^2
  have hder : HasDerivAt F (derivativeK s L v) v.2 := derivativeK_deriv (s:=(s:ℂ)) (L:=L) (v:=v) hF
  have hf : ContinuousAt F v.2 := hder.continuousAt
  have hh : ContinuousAt H v.2 := waveSin_cut_continuous s L v ha.continuousAt hb.continuousAt
  have h₁ : ContinuousAt (fun k : ℂ => F k*cosProjection k) v.2 :=
    hf.mul cosProjection_continuous.continuousAt
  have h₂ : ContinuousAt (fun k : ℂ => H k*(firstOverlap k)^2) v.2 :=
    hh.mul (firstOverlap_continuous.continuousAt.pow 2)
  have hr : ContinuousAt R v.2 := h₁.add h₂
  have hrat (k : ℂ) (hn : k ≠ 0) : projectedGreen s L v.1 k = 2*R k/(k*F k) :=
    projectedGreen_eq (s:=(s:ℂ)) (L:=L) v.1 hn
  have hs := residue_of_slope F R (projectedGreen s L v.1) v.2 (derivativeK s L v) 2 hk hd hz hder hr hrat
  have hbase : -(v.2+v.2)*2*R v.2/(v.2*derivativeK s L v) = groundPole s L v := by
    simp only [R,F,H,Prod.mk.eta,hz,zero_mul,zero_add,groundPole,signedResidue]
    exact projected_pole_value _ _ _ _ hk hd
  rw [hbase] at hs
  exact hs

set_option maxHeartbeats 1000000 in
/-- Uniform in parameters near the isolated first mode. This limit proves
the scalar residue from the unreduced double integral defining projectedGreen. -/
theorem near_first_projected_residue (s : ℝ) (L : ℂ) :
    ∀ᶠ v : BarrierParameters in 𝓝 (modeReference (Real.pi:ℂ)),
      scaledOffset s L v=0 → Tendsto (fun k : ℂ => (v.2^2-k^2)*projectedGreen s L v.1 k)
        (𝓝[≠] v.2) (𝓝 (groundPole s L v)) := by
  have hsl := first_slit s
  obtain ⟨hA,hB⟩ := waveAB_analytic (L:=L) hsl
  have hdk : ∀ᶠ v : BarrierParameters in 𝓝 (modeReference (Real.pi:ℂ)), derivativeK s L v ≠ 0 :=
    (derivativeK_continuous (L:=L) hsl).eventually_ne
      (show derivativeK s L (modeReference (Real.pi:ℂ)) ≠ 0 by rw [derivativeK_base hsl]; simp)
  have hkn : ∀ᶠ v : BarrierParameters in 𝓝 (modeReference (Real.pi:ℂ)), v.2 ≠ 0 :=
    (continuous_snd : Continuous (Prod.snd : BarrierParameters → ℂ)).continuousAt.eventually_ne
      (show (modeReference (Real.pi:ℂ)).2 ≠ 0 from Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  filter_upwards [hA.eventually_analyticAt, hB.eventually_analyticAt, hdk,hkn,
    (offset_mode_analytic (ℓ:=L) hsl).eventually_analyticAt] with v ha hb hd hk hF
  exact projected_residue_at_zero s L v ha hb hd hk hF

end ABCFormal.OffsetResidue
