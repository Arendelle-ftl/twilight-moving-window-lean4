import ABCFormal.ProfilePropagation
import ABCFormal.ProfileResonanceAction
import ABCFormal.ProfileBoxResidue

/-! A single fixed potential shape and the actual late-envelope coefficient.
The coordinate on the barrier is measured from its left edge, after a
free well of length a. Outside the barrier the continuum floor is zero.
The data of a Barrier contain no spectral or asymptotic assumptions. -/
noncomputable section
namespace ABCFormal.ProfileModel
open Complex Set Filter MeasureTheory Metric
open ProfileTransfer ProfileBasis ProfileBox
open scoped Topology Interval

structure Barrier where
  a : ℝ
  d : ℝ
  U : ℝ → ℝ
  finite : FiniteProfile U
  well_pos : 0<a
  width_pos : 0<d
  nonneg : ∀ x ∈ Icc 0 d, 0≤U x
  bounded : ∃ M : ℝ, ∀ x ∈ Icc 0 d, U x≤M
  full : ∀ s t : ℝ, 0≤s → s<t → t≤d → 0<∫ x in s..t, U x

namespace Barrier
variable (B : Barrier)
def length := ∫ x in (0:ℝ)..B.d, Real.sqrt (B.U x)
def action (q : ℝ) := q * B.length
def transfer := entries (neumann B.finite) (dirichlet B.finite) B.d
def K (q : ℝ) := v B.finite q B.d
def Fzero (q : ℝ) := (B.transfer.D q 0).re + B.a*B.K q
def wall (q : ℝ) := ProfilePole.regularWall B.transfer B.a q
def spatialSlope (q : ℝ) := ProfilePole.spatialSlope B.transfer B.a q
def Gamma (P : ℝ → ℂ) (q : ℝ) := -2*((P q)^2).im
def resonanceAction (P : ℝ → ℂ) (q : ℝ) :=
  ∫ x in (0:ℝ)..B.d, Real.sqrt (q^2*B.U x-((P q)^2).re)
def poleWeight (P : ℝ → ℂ) (q : ℝ) :=
  ‖factor (P q) (B.spatialSlope q (P q)) (deriv (B.wall q) (P q))‖ * size B.a (P q)
def endpointWeight := size B.a 0 / (2*Real.sqrt Real.pi)
def poleNorm (P : ℝ→ℂ) (J : ℝ→ℂ→ℂ) (q : ℝ) := B.poleWeight P q * ‖J q (P q)‖
def tailNorm (J : ℝ→ℂ→ℂ) (q : ℝ) := B.endpointWeight * ‖J q 0‖/(B.Fzero q)^2
def twilight (P : ℝ→ℂ) (J : ℝ→ℂ→ℂ) (q : ℝ) :=
  Action.lateRoot (Action.balanceData (B.poleNorm P J q) (B.tailNorm J q) (Gamma P q))
def boxedSource (_ : ℝ) := overlap B.a

theorem real_transfer : ProfilePole.RealTransfer B.transfer :=
  realTransfer _ _ (neumann_initial B.finite) (dirichlet_initial B.finite) B.width_pos.le

theorem transfer_limit : ProfilePole.AsymptoticTransfer B.transfer univ B.K :=
  ProfilePropagation.actual_asymptotic B.finite B.width_pos B.nonneg B.full univ

theorem K_top : Tendsto B.K atTop atTop :=
  ProfilePropagation.slope_atTop B.finite B.width_pos B.nonneg B.full

theorem length_pos : 0<B.length := by
  obtain ⟨M,hM⟩ := B.bounded
  have hU : ∀ᵐ x ∂volume.restrict (Ioc 0 B.d), 0≤B.U x ∧ B.U x≤M :=
    (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono fun x hx =>
      ⟨B.nonneg x ⟨hx.1.le,hx.2⟩,hM x ⟨hx.1.le,hx.2⟩⟩
  have h := B.full 0 B.d le_rfl B.width_pos le_rfl
  rw [intervalIntegral.integral_of_le B.width_pos.le] at h
  simpa [length,ProfileResonanceAction.length,intervalIntegral.integral_of_le B.width_pos.le] using
    ProfileResonanceAction.length_pos B.finite.measurable.aestronglyMeasurable hU h

theorem action_top : Tendsto B.action atTop atTop := tendsto_id.atTop_mul_const B.length_pos

theorem log_transfer : Tendsto (fun q => Real.log (B.K q)/B.action q) atTop (𝓝 1) := by
  have h := ProfileTerminal.slope_profile_action B.finite B.width_pos B.nonneg B.full
  have hh := h.div_const B.length
  change Tendsto _ _ (𝓝 (B.length/B.length)) at hh
  rw [div_self B.length_pos.ne'] at hh
  exact hh.congr (fun q => by dsimp [action,K]; ring)

/-- The zero-energy outgoing solution has value D+aC at the wall. -/
theorem threshold_wall_limit : Tendsto (fun q => B.Fzero q/B.K q) atTop (𝓝 B.a) := by
  have hd := B.transfer_limit.smallD 0 (mem_univ _) (fun _ => 0) tendsto_const_nhds
  have h := (Complex.continuous_re.tendsto _).comp hd
  simp only [Complex.zero_re] at h
  apply (show Tendsto _ atTop (𝓝 B.a) by simpa using h.add_const B.a).congr'
  filter_upwards [B.K_top.eventually_gt_atTop 0] with q hq
  dsimp [Fzero]
  field_simp [hq.ne']

/-- A pole is selected from the energy-holomorphic transfer, including its
simplicity, local uniqueness, sign and the two residue factors. -/
structure GroundPole (P : ℝ→ℂ) : Prop where
  near : Tendsto P atTop (𝓝 (freq B.a:ℂ))
  simple : ∃ r : ℝ, 0<r ∧ ∀ᶠ q in atTop,
    P q ∈ closedBall (freq B.a:ℂ) r ∧ 0<(P q).re ∧ (P q).im<0 ∧
    B.wall q (P q)=0 ∧ deriv (B.wall q) (P q)≠0 ∧
    ∀ w ∈ closedBall (freq B.a:ℂ) r, w≠0 → B.wall q w=0 → w=P q
  width : Tendsto (fun q => B.K q^2 * Gamma P q) atTop (𝓝 (4*(freq B.a)^3/B.a))
  deriv_limit : Tendsto (fun q => deriv (B.wall q) (P q)/(B.K q:ℂ)) atTop
    (𝓝 (-(B.a:ℂ)/(freq B.a:ℂ)))
  slope_limit : Tendsto (fun q => B.spatialSlope q (P q)/(B.K q:ℂ)) atTop (𝓝 1)

theorem exists_ground_pole : ∃ P : ℝ→ℂ, B.GroundPole P := by
  obtain ⟨r,hr,_,P,hP,hs,hw,hd,hk⟩ := ProfilePole.physical_first_pole B.well_pos
    isOpen_univ (mem_univ _) B.real_transfer B.K_top B.transfer_limit
    (Eventually.of_forall fun q => (normalizedWall_diff (neumann B.finite) (dirichlet B.finite)
      B.d B.a B.K q).differentiableOn)
  exact ⟨P,hP,⟨r,hr,hs⟩,hw,hd,hk⟩

theorem pole_weight_limit {P : ℝ→ℂ} (hP : B.GroundPole P) :
    Tendsto (B.poleWeight P) atTop (𝓝 (scale B.a)) := by
  have h := (boxed_limits B.well_pos hP.near hP.slope_limit hP.deriv_limit).2.1
  apply h.congr'
  filter_upwards [B.K_top.eventually_gt_atTop 0] with q hq
  dsimp [poleWeight,factor]
  rw [mul_div_assoc',div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hq.ne')]

theorem observed_resonance_action {P : ℝ→ℂ} (hP : B.GroundPole P) (X : ℝ→ℝ) {k : ℝ}
    (hX : Tendsto (fun q => X q/B.action q) atTop (𝓝 k)) :
    Tendsto (fun q => B.action q-B.resonanceAction P q) atTop (𝓝 0) ∧
    Tendsto (fun q => X q/B.resonanceAction P q) atTop (𝓝 k) := by
  obtain ⟨M,hM⟩ := B.bounded
  have hE := (Complex.continuous_re.tendsto _).comp (hP.near.pow 2)
  have hp := freq_pos B.well_pos
  have he : 0<(((freq B.a:ℝ):ℂ)^2).re := by rw [← Complex.ofReal_pow]; exact sq_pos_of_pos hp
  have hb := (hE.eventually (lt_mem_nhds he)).and (hE.eventually_le_const
    (lt_add_one (((freq B.a:ℝ):ℂ)^2).re))
  have hh := ProfileResonanceAction.interval_resonance_action (X:=X) (c:=k) B.width_pos
    B.finite.measurable.aestronglyMeasurable
    (fun x hx => ⟨B.nonneg x ⟨hx.1.le,hx.2⟩,hM x ⟨hx.1.le,hx.2⟩⟩)
    B.full (hb.mono fun _ h => ⟨h.1.le,h.2⟩)
  exact ⟨hh.2.1,hh.2.2 hX⟩

/-- A source transform may carry any common q-dependent normalization.
The boxed and capped corollaries derive this overlap condition from
the respective spatial preparations. -/
theorem source_twilight {P : ℝ→ℂ} (hP : B.GroundPole P) (J : ℝ→ℂ→ℂ) {j : ℝ} (hj : 0<j)
    (hJ : Tendsto (fun q => ‖J q (P q)‖/‖J q 0‖) atTop (𝓝 j)) :
    (∀ᶠ q in atTop, ∀ x : ℝ, (3<x ∧ B.poleNorm P J q*Real.exp (-x/2)=
      B.tailNorm J q*(Gamma P q/x)^(3/2:ℝ)) ↔ x=B.twilight P J q) ∧
    Tendsto (fun q => B.twilight P J q/B.action q) atTop (𝓝 10) ∧
    Tendsto (fun q => B.twilight P J q/B.resonanceAction P q) atTop (𝓝 10) := by
  have hω := freq_pos B.well_pos
  have ha := B.well_pos
  have hw : 0<4*(freq B.a)^3/B.a := by positivity
  have hT : 0<B.endpointWeight := div_pos (size_zero_pos ha)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
  have hh := ProfileBalance.from_transfer B.well_pos.ne' hw (scale_pos ha) hj hT B.action_top
    (B.K_top.eventually_gt_atTop 0) B.log_transfer B.threshold_wall_limit
    (show Tendsto (fun q => Gamma P q*B.K q^2) _ _ by simpa only [mul_comm] using hP.width)
    (B.pole_weight_limit hP) (fun q => norm_nonneg (J q 0)) hJ
  exact ⟨hh.1,hh.2,(B.observed_resonance_action hP (B.twilight P J) hh.2).2⟩

theorem boxed_twilight (B : Barrier) :
    ∃ P : ℝ→ℂ, B.GroundPole P ∧
      Tendsto (B.poleNorm P B.boxedSource) atTop (𝓝 1) ∧
      (∀ᶠ q in atTop, ∀ x : ℝ, (3<x ∧ B.poleNorm P B.boxedSource q * Real.exp (-x/2)=
        B.tailNorm B.boxedSource q*(Gamma P q/x)^(3/2:ℝ)) ↔ x=B.twilight P B.boxedSource q) ∧
      Tendsto (fun q => B.twilight P B.boxedSource q / B.action q) atTop (𝓝 10) ∧
      Tendsto (fun q => B.twilight P B.boxedSource q / B.resonanceAction P q) atTop (𝓝 10) := by
  obtain ⟨P,hp⟩ := B.exists_ground_pole
  have ho := (continuous_overlap B.a).continuousAt.tendsto.comp hp.near |>.norm
  rw [overlap_at_frequency B.well_pos,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (scale_pos B.well_pos))] at ho
  have hnorm := (B.pole_weight_limit hp).mul ho
  have hzero : overlap B.a 0 ≠ 0 := fun h => by
    have hh := overlap_zero_pos B.well_pos
    simp [h] at hh
  refine ⟨P, hp, ?_,
    B.source_twilight hp B.boxedSource (div_pos (one_div_pos.mpr (scale_pos B.well_pos))
      (norm_pos_iff.mpr hzero)) (ho.div_const _)⟩
  change Tendsto (fun q => B.poleWeight P q * ‖overlap B.a (P q)‖) atTop (𝓝 1)
  simpa [Function.comp_def, (scale_pos B.well_pos).ne'] using! hnorm

end Barrier
end ABCFormal.ProfileModel
