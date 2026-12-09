import ABCFormal.OffsetPole
import ABCFormal.OffsetProjection
import ABCFormal.SquareFourier

/-! ## First-pole envelope for the normalized boxed ground state

The well is the unit interval.  Write b² for the barrier height above the
exterior threshold, -s² for that threshold relative to the well floor,
and L for the barrier width.  The scalar survival observable uses
√2 sin(πx) at both ends of the Green kernel. -/
noncomputable section
namespace ABCFormal.OffsetResult

open Filter Set Twilight
open scoped Topology

/-- Actual physical parameters of the rescaled outgoing equation. -/
def parameters (s L b : ℝ) (k : ℂ) : BarrierParameters :=
  let q : ℂ := Real.sqrt (b^2-s^2)
  ((1/q, Complex.exp (-2*(L:ℂ)*q)), k)

def poleModulus (s L b : ℝ) (k : ℂ) : ℝ :=
  ‖OffsetResidue.groundPole s L (parameters s L b k)‖

/-- The two factors √2 from the normalized preparation multiply to two. -/
def tailModulus (s b L : ℝ) : ℝ :=
  2 * ‖fourierLead (Square.survivalFactor s b L 0)‖

theorem tailModulus_eq {s b L : ℝ} (hs : 0 ≤ s) (hb : 0 < b) (hL : 0 < L) :
    tailModulus s b L = Square.tail s b L (Square.survivalNumerator s) := by
  have hsp := Square.slope_pos hs hb hL
  have hphase : ‖Complex.exp (-(3*(Real.pi:ℂ)/4)*Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [tailModulus, fourierLead_phase, norm_mul, hphase, one_mul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt Real.pi/2),
    Square.survivalFactor, Square.delta_zero hb.ne', norm_div, norm_mul,
    norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hsp]
  have he : Square.modeOverlap s 0 =
      ((∫ x : ℝ in (0)..1, Square.h s x * Real.sin (Real.pi*x) : ℝ):ℂ) := by
    unfold Square.modeOverlap
    simp only [Square.well_zero, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Square.ground_overlap_pos hs)]
  unfold Square.tail Square.survivalNumerator
  ring

/-- Dimensionless lifetime count Γ t, defined by the late envelope equation. -/
def lifetimeCount (s L b : ℝ) (k : ℂ) : ℝ :=
  Action.lateRoot (Action.balanceData (poleModulus s L b k) (tailModulus s b L)
    (outgoingEnergyWidth k))

def crossing (a d γ x : ℝ) : Prop := 3 < x ∧
  a * Real.exp (-x/2) = d * (γ/x)^(3/2:ℝ)

/-- The threshold action, outgoing resonance, width, and residue in the same
scalar observable. All conclusions refer to a single branch of zeros.
A is the case s=0. B allows a strictly lower exterior energy -s². -/
theorem fixed_width_ground_envelope_with_scaled {s L : ℝ} (hs : 0 ≤ s) (hL : 0 < L) :
    ∃ k : ℝ → ℂ,
      Tendsto k atTop (𝓝 (Real.pi:ℂ)) ∧
      (∀ᶠ b : ℝ in atTop, OffsetBranch.scaledOffset s L (parameters s L b (k b)) = 0) ∧
      (∀ᶠ b : ℝ in atTop,
        OffsetPole.denominator (k b) (OffsetBranch.exterior s (k b))
          (rightBarrierRoot b (OffsetBranch.exterior s (k b))) L = 0) ∧
      (∀ᶠ b : ℝ in atTop,
        let v := parameters s L b (k b)
        Tendsto (fun j : ℂ => ((k b)^2-j^2)*OffsetResidue.projectedGreen s L v.1 j)
          (𝓝[≠] k b) (𝓝 (OffsetResidue.groundPole s L v))) ∧
      Tendsto (fun b => poleModulus s L b (k b)) atTop (𝓝 1) ∧
      Tendsto (fun b => outgoingEnergyWidth (k b)*b^2*Real.exp (2*b*L)) atTop
        (𝓝 (16*Real.pi^2*Real.sqrt (Real.pi^2+s^2))) ∧
      (∀ᶠ b : ℝ in atTop, ∀ x : ℝ,
        crossing (poleModulus s L b (k b)) (tailModulus s b L)
          (outgoingEnergyWidth (k b)) x ↔ x = lifetimeCount s L b (k b)) ∧
      Tendsto (fun b => lifetimeCount s L b (k b)/(b*L)) atTop (𝓝 10) := by
  obtain ⟨k,p,hk,hp,hdisp,hpdef,hscaled,hz⟩ := OffsetBranch.exists_physical_offset_ground s L hL
  have hp₀ : 0 < Real.sqrt (Real.pi^2+s^2) := by positivity
  have hD : ∀ᶠ b : ℝ in atTop, p b^2=k b^2+(s:ℂ)^2 := Filter.Eventually.of_forall hdisp
  have hz' : ∀ᶠ b : ℝ in atTop, OffsetPole.denominator (k b) (p b) (rightBarrierRoot b (p b)) L=0 := hz
  have hparams : Tendsto (fun b : ℝ => parameters s L b (k b)) atTop
      (𝓝 (modeReference (Real.pi:ℂ))) :=
    ((physical_parameters_tendsto hL).comp (OffsetBranch.physical_height_tendsto s)).prodMk_nhds hk
  have ha : Tendsto (fun b => poleModulus s L b (k b)) atTop (𝓝 1) := by
    simpa only [poleModulus, norm_one, Function.comp_apply] using ((OffsetResidue.groundPole_limit s L).comp hparams).norm
  have hwidth := OffsetPole.first_width_rescaled hL hk hp hD hz'
  have hγ : ∀ᶠ b : ℝ in atTop, 0 < outgoingEnergyWidth (k b) := by
    have hre := (Complex.continuous_re.tendsto _).comp hp
    filter_upwards [hre.eventually (Ioi_mem_nhds (show 0 < (Real.sqrt (Real.pi^2+s^2):ℂ).re
        from hp₀)),hD,hz'] with b hpb hd hb
    exact OffsetPole.width_pos hL.le hpb hd (rightBarrierRoot_sq b (p b)) hb
  have ht := OffsetPole.first_twilight_of_matching hs hL (Square.survivalNumerator_pos hs)
    (by norm_num : 0<(1:ℝ)) hp₀ ha hk hp hD hz'
  have hX : Tendsto (fun b => lifetimeCount s L b (k b)/(b*L)) atTop (𝓝 10) := by
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    simp only [lifetimeCount,tailModulus_eq hs hb hL]
  have hscale : Tendsto (fun b : ℝ => b*L) atTop atTop :=
    Tendsto.atTop_mul_const hL tendsto_id
  have hlarge : Tendsto (fun b => lifetimeCount s L b (k b)) atTop atTop := by
    apply (Tendsto.pos_mul_atTop (by norm_num : 0 < (10:ℝ)) hX hscale).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    exact div_mul_cancel₀ _ (mul_pos hb hL).ne'
  refine ⟨k,hk,hscaled,?_,?_,ha,hwidth,?_,hX⟩
  · filter_upwards [hz'] with b hb
    simpa only [← hpdef b] using hb
  · filter_upwards [hparams.eventually (OffsetResidue.near_first_projected_residue s L),hscaled]
      with b hres hzero
    exact hres hzero
  · filter_upwards [hlarge.eventually_gt_atTop 3,
      ha.eventually (Ioi_mem_nhds (by norm_num : 0<(1:ℝ))),hγ,
      eventually_gt_atTop (0:ℝ)] with b hx hab hgb hb
    have hd : 0 < tailModulus s b L := by
      rw [tailModulus_eq hs hb hL]
      exact div_pos (Square.survivalNumerator_pos hs) (sq_pos_of_pos (Square.slope_pos hs hb hL))
    have he := Action.lateRoot_spec_of_gt hx
    intro x
    constructor
    · rintro ⟨hxx, hxEq⟩
      exact Action.balance_strictMonoOn.injOn hxx.le hx.le
        (((Action.envelope_iff hab hd hgb (by linarith : 0<x)).mp hxEq).trans he.symm)
    · rintro rfl
      exact ⟨hx,(Action.envelope_iff hab hd hgb (by linarith)).mpr he⟩

theorem fixed_width_ground_envelope {s L : ℝ} (hs : 0 ≤ s) (hL : 0 < L) :
    ∃ k : ℝ → ℂ,
      Tendsto k atTop (𝓝 (Real.pi:ℂ)) ∧
      (∀ᶠ b : ℝ in atTop,
        OffsetPole.denominator (k b) (OffsetBranch.exterior s (k b))
          (rightBarrierRoot b (OffsetBranch.exterior s (k b))) L = 0) ∧
      (∀ᶠ b : ℝ in atTop,
        let v := parameters s L b (k b)
        Tendsto (fun j : ℂ => ((k b)^2-j^2)*OffsetResidue.projectedGreen s L v.1 j)
          (𝓝[≠] k b) (𝓝 (OffsetResidue.groundPole s L v))) ∧
      Tendsto (fun b => poleModulus s L b (k b)) atTop (𝓝 1) ∧
      Tendsto (fun b => outgoingEnergyWidth (k b)*b^2*Real.exp (2*b*L)) atTop
        (𝓝 (16*Real.pi^2*Real.sqrt (Real.pi^2+s^2))) ∧
      (∀ᶠ b : ℝ in atTop, ∀ x : ℝ,
        crossing (poleModulus s L b (k b)) (tailModulus s b L)
          (outgoingEnergyWidth (k b)) x ↔ x = lifetimeCount s L b (k b)) ∧
      Tendsto (fun b => lifetimeCount s L b (k b)/(b*L)) atTop (𝓝 10) := by
  obtain ⟨k,hk,_,h⟩ := fixed_width_ground_envelope_with_scaled hs hL
  exact ⟨k,hk,h⟩

end ABCFormal.OffsetResult
