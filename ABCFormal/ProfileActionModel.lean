import ABCFormal.ProfilePositiveThreshold
import ABCFormal.ProfileActionRay

/-! Identification of the actual Fourier coefficient with the norm used in
the geometric twilight theorem. All positivity assumptions in the fixed-q
spectral criterion are discharged from the repulsive profile. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Set Filter Complex MeasureTheory ProfileTransfer ProfileBasis ProfileEndpoint ProfileBox
open scoped Topology Interval
variable (B : ProfileModel.Barrier)

/-- A fixed repulsive finite-jump profile has a nonzero unwindowed t^-3/2
coefficient on the well, and the squared-norm integral of the leading vector
is the exact coefficient used in the boxed crossover. -/
theorem boxed_whole_threshold (q : ℝ) :
    (∀ x ∈ Ioo 0 B.a, fourierLead (B.multiplier q x 0)≠0 ∧
      Tendsto (fun t:ℝ => t^(3/2:ℝ) • fullFourier
        (fun z => rootEnergy z*B.multiplier q x z) t) atTop
        (𝓝 (fourierLead (B.multiplier q x 0)))) ∧
    Real.sqrt (∫ x : ℝ in (0:ℝ)..B.a, ‖fourierLead (B.multiplier q x 0)‖^2) =
      B.tailNorm B.boxedSource q := by
  have h0 := B.threshold_wall_pos q
  constructor
  · intro x hx
    apply full_boxed_endpoint _ _ B.well_pos B.width_pos.le (neumann_initial B.finite q)
      (dirichlet_initial B.finite q) (B.finite.scale (q^2)) _ hx.1
    change B.jost q 0≠0
    rw [B.jost_zero]; exact Complex.ofReal_ne_zero.mpr h0.ne'
  · exact B.boxed_tail_is_jump_norm q

end ABCFormal.ProfileModel.Barrier
