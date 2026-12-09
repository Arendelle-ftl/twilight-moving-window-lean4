import ABCFormal.ProfileCapMass
import ABCFormal.ProfileCapResult

/-! The total mass of the wall-slope-one cap mode converges to the mass of
the free first Dirichlet mode. The barrier and full evanescent tail are
integrated in this conclusion. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Set Filter Real MeasureTheory ProfileTransfer ProfileWall ProfilePoleCap ProfileBox
open scoped Topology Interval
variable (B : ProfileModel.Barrier)

/-- The three physical contributions to the cap norm at momentum k. -/
theorem capMass_split {k h : ℝ→ℝ} {q : ℝ} (hk : k q≠0) :
    B.capMass (fun r => (k r)^2) h q =
      (size B.a (k q:ℂ))^2 +
        (∫ x in (0:ℝ)..B.d, (capValue B.finite B.a q (k q) x)^2) +
        (capValue B.finite B.a q (k q) B.d)^2 / (2*h q) := by
  let ρ := fun x : ℝ => ‖(B.regular q).y ((k q)^2:ℝ) x‖^2
  have hc : Continuous ρ := ((B.regular q).cy _).norm.pow 2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0:ℝ) B.a (μ:=volume))
    (hc.intervalIntegrable B.a (B.a+B.d) (μ:=volume))
  have hwell : (∫ x in (0:ℝ)..B.a, ρ x) = (size B.a (k q:ℂ))^2 := by
    rw [size,Real.sq_sqrt (intervalIntegral.integral_nonneg B.well_pos.le (fun _ _ => sq_nonneg _))]
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x ∂volume, x≠B.a := by simp [ae_iff]
    filter_upwards [hne] with x hne hx
    rw [uIoc_of_le B.well_pos.le] at hx
    change ‖(ProfileWall.regular B.finite B.a q).y ((k q)^2:ℝ) x‖^2=_
    rw [(regular_well B.finite (lt_of_le_of_ne hx.2 hne) q _).1,(real_well hk x).1,
      mode_eq (Complex.ofReal_ne_zero.mpr hk),Complex.ofReal_div,Complex.ofReal_sin,Complex.ofReal_mul]
  have hbar : (∫ x in B.a..(B.a+B.d), ρ x) =
      ∫ x in (0:ℝ)..B.d, (capValue B.finite B.a q (k q) x)^2 := by
    have hshift := intervalIntegral.integral_comp_add_right (a:=0) (b:=B.d) ρ B.a
    rw [zero_add,add_comm B.d B.a] at hshift
    rw [← hshift]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le B.width_pos.le] at hx
    dsimp [ρ,regular]
    rw [add_comm x B.a,(regular_barrier_data B.finite hk B.a q hx.1).1,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hex := (regular_barrier_data B.finite hk B.a q B.width_pos.le).1
  change (∫ x in (0:ℝ)..(B.a+B.d),ρ x)+_ = _
  rw [←hsplit,hwell,hbar]
  change _ + ‖(ProfileWall.regular B.finite B.a q).y ((k q)^2:ℝ) (B.a+B.d)‖^2/(2*h q) = _
  rw [hex,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- Convergence of the full normalization of a positive cap mode to the
boxed normalization. The returned number is a/(2 p₁²). -/
theorem capMass_limit {k : ℝ→ℝ} {vc : ℝ} (hvc : 0<vc)
    (hk : Tendsto k atTop (𝓝 (freq B.a)))
    (hRobin : ∀ᶠ q in atTop,
      capSlope B.finite B.a q (k q) B.d+
        rootH vc q (k q)*capValue B.finite B.a q (k q) B.d=0) :
    Tendsto (B.capMass (fun q => (k q)^2) (fun q => rootH vc q (k q))) atTop
      (𝓝 ((1/scale B.a)^2)) := by
  let f := fun q x => capValue B.finite B.a q (k q) x
  obtain ⟨g,hg,hgdom⟩ := ProfileCapMass.uniform_barrier B.finite B.width_pos B.nonneg B.full
    (freq_pos B.well_pos) hk hRobin
  have hc (q : ℝ) : Continuous (f q) :=
    (Complex.continuous_re.comp ((neumann B.finite q).cy _)).mul continuous_const |>.add
      ((Complex.continuous_re.comp ((ProfileBasis.dirichlet B.finite q).cy _)).mul continuous_const)
  have he : Tendsto (fun q => f q B.d) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=g) _ hg
    filter_upwards [hgdom] with q hq
    exact hq B.d (right_mem_Icc.mpr B.width_pos.le)
  have hbar : Tendsto (fun q => ∫ x in (0:ℝ)..B.d, (f q x)^2) atTop (𝓝 0) := by
    have hgg := (hg.pow 2).const_mul B.d
    rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hgg
    apply squeeze_zero' (g:=fun q => B.d*(g q)^2)
      (.of_forall (fun q => intervalIntegral.integral_nonneg B.width_pos.le (fun x _ => sq_nonneg (f q x)))) _ hgg
    filter_upwards [hgdom] with q hq
    have hh := intervalIntegral.integral_mono_on (μ:=volume) B.width_pos.le
      (((hc q).fun_pow 2).intervalIntegrable (0:ℝ) B.d)
      (intervalIntegrable_const (c:=(g q)^2)) (fun x hx => by
        have h₁ := hq x hx
        exact sq_abs (f q x) ▸ (sq_le_sq₀ (abs_nonneg (f q x)) ((abs_nonneg _).trans h₁)).2 h₁)
    simpa using hh
  have hH := (rootH_top vc hvc hk).const_mul_atTop (by norm_num : (0:ℝ)<2)
  have htail := (he.pow 2).div_atTop hH
  have hkC := Complex.continuous_ofReal.continuousAt.tendsto.comp hk
  have hwell := ((continuous_size B.a).continuousAt.tendsto.comp hkC).pow 2
  rw [size_at_frequency B.well_pos] at hwell
  have hh := (hwell.add hbar).add htail
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [hk.eventually_ne (freq_pos B.well_pos).ne'] with q hq
  exact (capMass_split B (h:=fun r => rootH vc r (k r)) hq).symm

/-- The full cap norm limit stated directly for a selected physical mode. -/
theorem physical_cap_mass_limit {k : ℝ→ℝ} {vc : ℝ} (hvc : 0<vc) (hk : B.CappedGround vc k) :
    Tendsto (B.capMass (fun q => (k q)^2) (fun q => rootH vc q (k q))) atTop
      (𝓝 ((1/scale B.a)^2)) := by
  apply capMass_limit B hvc hk.near
  filter_upwards [hk.mode] with q hq
  obtain ⟨hk',_,_,_,hR,_⟩ := hq
  obtain ⟨hy,hv⟩ := regular_barrier_data B.finite hk'.ne' B.a q B.width_pos.le
  change (ProfileWall.regular B.finite B.a q).v ((k q)^2:ℝ) (B.a+B.d)+
    (rootH vc q (k q):ℂ)*(ProfileWall.regular B.finite B.a q).y ((k q)^2:ℝ) (B.a+B.d)=0 at hR
  rwa [hv,hy,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_eq_zero] at hR

end ABCFormal.ProfileModel.Barrier
