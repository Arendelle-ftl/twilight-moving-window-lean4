import ABCFormal.ProfileStrongInputs
import ABCFormal.ProfileActionL2

/-! Strong L² convergence for the entire well-detected continuum, with the
actual normalized boxed and capped sources. The limits are taken in time
for each fixed height, with the coefficient vector retained before taking
the spatial norm. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Complex Set Filter MeasureTheory ProfileBox ProfileEndpoint ProfileTransfer ProfileBasis ProfilePoleCap
open scoped Topology Interval

theorem boxedGreenEvolution_strong (B : Barrier) (q : ℝ) :
    Tendsto (fun t : ℝ => Real.sqrt (∫ x in (0:ℝ)..B.a,
      ‖t^(3/2:ℝ) • B.boxedGreenEvolution q x t - fourierLead (B.multiplier q x 0)‖^2))
      atTop (𝓝 0) := by
  have h0 : B.jost q 0≠0 := by
    rw [B.jost_zero]; exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  simp only [B.boxedGreenEvolution_eq]
  exact ProfileDetector.source_strong_L2 (neumann B.finite q) (dirichlet B.finite q)
    B.well_pos.le B.width_pos.le (neumann_initial B.finite q) (dirichlet_initial B.finite q)
    (B.finite.scale (q^2)) h0 (fun z _ => projection_analytic B.well_pos.le z) B.boxed_energy_high

theorem capGreenEvolution_strong (B : Barrier) {e h : ℝ→ℝ} {q : ℝ} (hh : 0<h q)
    (hr : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0) :
    Tendsto (fun t : ℝ => Real.sqrt (∫ x in (0:ℝ)..B.a,
      ‖t^(3/2:ℝ) • B.capGreenEvolution e h q x t - fourierLead (B.capMultiplier e h q x 0)‖^2))
      atTop (𝓝 0) := by
  have h0 : B.jost q 0≠0 := by
    rw [B.jost_zero]; exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  obtain ⟨ha,hhigh⟩ := B.cap_energy_inputs hh hr
  have H := ProfileDetector.source_strong_L2 (neumann B.finite q) (dirichlet B.finite q)
    B.well_pos.le B.width_pos.le (neumann_initial B.finite q) (dirichlet_initial B.finite q)
    (B.finite.scale (q^2)) h0 ha hhigh
  apply H.congr
  intro t
  apply congrArg Real.sqrt
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ x ∂volume, x≠B.a := by simp [ae_iff]
  filter_upwards [hne] with x hne hx
  rw [uIoc_of_le B.well_pos.le] at hx
  rw [B.capGreenEvolution_eq (e:=e) (h:=h) ⟨hx.1.le,lt_of_le_of_ne hx.2 hne⟩ hh hr]
  rfl

/-- For the actual nodeless capped branch no independent matching
condition remains. The norm of the limiting vector is the coefficient d
in the previously established late-envelope balance. -/
theorem capped_ground_strong (B : Barrier) {vc : ℝ} {k : ℝ→ℝ} (hk : B.CappedGround vc k) :
    let e := fun q => (k q)^2
    let h := fun q => rootH vc q (k q)
    ∀ᶠ q in atTop, Tendsto (fun t : ℝ => Real.sqrt (∫ x in (0:ℝ)..B.a,
      ‖t^(3/2:ℝ) • B.capGreenEvolution e h q x t - fourierLead (B.capMultiplier e h q x 0)‖^2))
      atTop (𝓝 0) ∧
      Real.sqrt (∫ x in (0:ℝ)..B.a, ‖fourierLead (B.capMultiplier e h q x 0)‖^2) =
        B.tailNorm (B.groundSource vc k) q := by
  dsimp only
  filter_upwards [hk.mode] with q hq
  exact ⟨B.capGreenEvolution_strong (e:=fun q => (k q)^2) (h:=fun q => rootH vc q (k q))
    hq.2.1 hq.2.2.2.2.1,B.cap_tail_is_fourier_norm _ _ q⟩

end ABCFormal.ProfileModel.Barrier
