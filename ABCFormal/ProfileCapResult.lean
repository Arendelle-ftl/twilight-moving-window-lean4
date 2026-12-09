import ABCFormal.ProfileCapSource
import ABCFormal.ProfilePoleCapNormalize

/-! Twilight for the actual normalized nodeless cap eigenstate of an
arbitrary full-support fixed-height profile. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Complex Set Filter MeasureTheory ProfileBox ProfilePoleCap
open scoped Interval Topology
variable (B : ProfileModel.Barrier)

/-- Normalization of the eigenfunction with its entire exponential tail.
Exterior position is measured from the exit b. -/
theorem cap_state_unit_mass {e h : ℝ→ℝ} {q : ℝ} (hh : 0<h q)
    (hvalue : (B.regular q).y (e q) (B.a+B.d)≠0) :
    let b := B.a+B.d
    let m : ℂ := Real.sqrt (B.capMass e h q)
    (∫ x in (0:ℝ)..b, ‖(B.regular q).y (e q) x/m‖^2) +
    (∫ y in Ioi (0:ℝ), ‖((B.regular q).y (e q) b/m)*(Real.exp (-(h q*y)):ℂ)‖^2)=1 := by
  dsimp only
  have hm := B.capMass_pos hh hvalue
  rw [cap_exterior_mass hh]
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt hm.le,intervalIntegral.integral_div]
  let W := ∫ x in (0:ℝ)..(B.a+B.d), ‖(B.regular q).y (e q) x‖^2
  let A := ‖(B.regular q).y (e q) (B.a+B.d)‖^2
  calc
    W / B.capMass e h q + A/B.capMass e h q/(2*h q) =
      (W+A/(2*h q))/B.capMass e h q := by ring
    _=1 := div_self hm.ne'

/-- A genuine cap branch selected from B and vc alone, with positive
interior state, a decaying exterior, and a Robin condition at the exit. -/
structure CappedGround (vc : ℝ) (k : ℝ→ℝ) : Prop where
  near : Tendsto k atTop (𝓝 (freq B.a))
  decay : Tendsto (fun q => rootH vc q (k q)) atTop atTop
  mode : ∀ᶠ q in atTop,
    let e := (k q)^2
    let h := rootH vc q (k q)
    let b := B.a+B.d
    0<k q ∧ 0<h ∧ h^2+e=q^2*vc ∧
    (∀ x∈Ioc 0 b, 0<((B.regular q).y e x).re) ∧
    (B.regular q).v e b+(h:ℂ)*(B.regular q).y e b=0 ∧ (B.regular q).y e b≠0

theorem exists_capped_ground (vc : ℝ) (hvc : 0<vc) : ∃ k : ℝ→ℝ, B.CappedGround vc k := by
  obtain ⟨k,hk,htop,hmode⟩ := actual_ground B.finite B.width_pos B.nonneg B.full B.well_pos vc hvc
  refine ⟨k,hk,htop,?_⟩
  filter_upwards [hmode] with q hp
  obtain ⟨hp,_,hh,hh2,hw,hb,hR⟩ := hp
  have hp' := (half_pos (freq_pos B.well_pos)).trans hp.1
  exact ⟨hp',hh,hh2,
    fun _ hx => regular_interior_pos B.finite hp'.ne' hw hb hx,
    regular_exit_robin B.finite hp'.ne' B.width_pos.le hb hR⟩

/-- For the open well/boundary Green observable, the normalized lowest
cap source has nonzero overlap at threshold and at the pole. Their ratio
at momentum p_q and 0 converges to one half. The late envelope solution
in lifetime units is asymptotic to ten threshold or resonance actions. -/
theorem capped_twilight (vc : ℝ) (hvc : 0<vc) :
    ∃ P : ℝ→ℂ, ∃ k : ℝ→ℝ, B.GroundPole P ∧ B.CappedGround vc k ∧
    let e := fun q => (k q)^2
    let h := fun q => rootH vc q (k q)
    let J := B.capSource e h
    Tendsto (fun q => ‖J q (P q)‖/‖J q 0‖) atTop (𝓝 (1/2:ℝ)) ∧
    (∀ᶠ q in atTop, ∀ x : ℝ, (3<x ∧ B.poleNorm P J q*Real.exp (-x/2)=
      B.tailNorm J q*(Gamma P q/x)^(3/2:ℝ)) ↔ x=B.twilight P J q) ∧
    Tendsto (fun q => B.twilight P J q/B.action q) atTop (𝓝 10) ∧
    Tendsto (fun q => B.twilight P J q/B.resonanceAction P q) atTop (𝓝 10) := by
  obtain ⟨P,hP⟩ := B.exists_ground_pole
  obtain ⟨k,hk⟩ := B.exists_capped_ground vc hvc
  let e := fun q => (k q)^2
  let h := fun q => rootH vc q (k q)
  have he : Tendsto (fun q => (e q:ℂ)) atTop (𝓝 ((freq B.a:ℂ)^2)) := by
    simpa only [e,Complex.ofReal_pow,Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hk.near.pow 2)
  have H := B.normalized_cap_ratio hP (e:=e) (h:=h) he hk.decay
    (Eventually.of_forall fun q => sq_nonneg _) (hk.mode.mono fun _ H => H.2.2.2.2.1)
    (hk.mode.mono fun _ H => H.2.2.2.2.2)
  exact ⟨P,k,hP,hk,H,B.source_twilight hP _ (by norm_num : (0:ℝ)<1/2) H⟩

end ABCFormal.ProfileModel.Barrier
