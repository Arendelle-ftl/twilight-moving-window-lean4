import ABCFormal.MovingGroundVectors
import ABCFormal.ProfileCapTotalMass

/-! Strong convergence in the actual half-line Hilbert space. The box test
has support only in the well; the unit cap norm still includes its complete
barrier and exterior mass. -/
noncomputable section
namespace ABCFormal.PaperCriteriaCap
open Filter Set Complex MeasureTheory ProfileModel ProfilePoleCap ProfileBox MovingGreen Twilight
open scoped Topology Interval

theorem inner_box_cap (B : Barrier) {vc : ℝ} {k : ℝ → ℝ} {q : ℝ}
    (hh : 0 < rootH vc q (k q)) :
    @inner ℂ HalfLineSpace _ (boxedVector B) (cappedVector B vc k q) =
      overlap B.a (k q) /
        (Real.sqrt (B.capMass (fun r => (k r)^2) (fun r => rootH vc r (k r)) q) : ℂ) := by
  let e := fun r => (k r)^2
  let h := fun r => rootH vc r (k r)
  let M : ℂ := Real.sqrt (B.capMass e h q)
  rw [cappedVector_eq B vc k q hh, L2.inner_def]
  have hbox := (prepared_memLp B (boxInput_cont B.well_pos) (by norm_num : (0:ℝ)<1)).coeFn_toLp
  have hcap := (prepared_memLp B (capInput_cont B e h q) hh).coeFn_toLp
  have hne : ∀ᵐ x : ℝ ∂halfLineMeasure, x ≠ B.a := by
    apply ae_restrict_of_ae
    simp [ae_iff]
  change (∫ x, @inner ℂ ℂ _ (boxedVector B x) (capVector B e h q hh x) ∂halfLineMeasure) = _
  have heq : (fun x => @inner ℂ ℂ _ (boxedVector B x) (capVector B e h q hh x)) =ᵐ[halfLineMeasure]
      (Iic B.a).indicator (fun x => mode (k q:ℂ) x * (box B.a x:ℂ) / M) := by
    filter_upwards [hbox,hcap,hne] with x hbx hcx hxa
    change boxedVector B x = _ at hbx
    change capVector B e h q hh x = _ at hcx
    rw [hbx, hcx, prepared_box_eq, RCLike.inner_apply']
    by_cases hx : x ≤ B.a
    · have hxb : x < B.a+B.d := hx.trans_lt (lt_add_of_pos_right _ B.width_pos)
      have hreg := (ProfileWall.regular_well B.finite (lt_of_le_of_ne hx hxa) q ((k q:ℂ)^2)).1
      rw [Set.indicator_of_mem (show x ∈ Iic B.a from hx)]
      simp only [boxInput, ite_eq_left hx, prepared, ProfileTransfer.join,
        ite_eq_right (not_le.mpr hxb), capInput, e, Complex.ofReal_pow,
        Barrier.regular, hreg, ProfileEndpoint.mode_energy, Complex.conj_ofReal, M]
      ring
    · simp [hx, boxInput]
  rw [integral_congr_ae heq]
  change (∫ x in Ioi (0:ℝ), (Iic B.a).indicator _ x) = _
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le B.well_pos.le, intervalIntegral.integral_div]
  rfl

theorem cappedVector_tendsto_boxedVector (B : Barrier) {vc : ℝ} (hv : 0 < vc)
    {k : ℝ → ℝ} (g : B.CappedGround vc k) :
    Tendsto (cappedVector B vc k) atTop (𝓝 (boxedVector B)) := by
  let e := fun r => (k r)^2
  let h := fun r => rootH vc r (k r)
  have hs := one_div_pos.mpr (scale_pos B.well_pos)
  have hn : Tendsto (fun q => Real.sqrt (B.capMass e h q)) atTop (𝓝 (1/scale B.a)) := by
    simpa only [Function.comp_def, Real.sqrt_sq hs.le] using
      (Real.continuous_sqrt.tendsto _).comp (B.physical_cap_mass_limit hv g)
  have hk := Complex.continuous_ofReal.continuousAt.tendsto.comp g.near
  have ho := ((continuous_overlap B.a).tendsto _).comp hk
  rw [overlap_at_frequency B.well_pos] at ho
  have hz := (Complex.continuous_ofReal.tendsto _).comp hn
  have hc := ho.div hz (Complex.ofReal_ne_zero.mpr hs.ne')
  rw [div_self (Complex.ofReal_ne_zero.mpr hs.ne')] at hc
  have hinner : Tendsto
      (fun q => @inner ℂ HalfLineSpace _ (boxedVector B) (cappedVector B vc k q))
      atTop (𝓝 1) := hc.congr' <|
    (g.decay.eventually_gt_atTop 0).mono fun _ hh => (inner_box_cap B hh).symm
  have hre := (Complex.continuous_re.tendsto _).comp hinner
  have htwo : Tendsto (fun q => 2 - 2 * (@inner ℂ HalfLineSpace _
      (boxedVector B) (cappedVector B vc k q)).re) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).sub (hre.const_mul 2)
  have hd : Tendsto (fun q => ‖cappedVector B vc k q - boxedVector B‖ ^ 2) atTop (𝓝 0) := by
    apply htwo.congr'
    filter_upwards [cappedVector_norm B g] with q hq
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), boxedVector_norm, hq]
    change 2 - 2 * (inner (𝕜 := ℂ) (boxedVector B) _).re = (1:ℝ)^2 - 2 * (inner (𝕜 := ℂ) (boxedVector B) _).re + 1^2
    ring
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto _).comp hd)

end ABCFormal.PaperCriteriaCap
