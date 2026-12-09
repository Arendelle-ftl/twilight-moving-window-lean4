import ABCFormal.MovingBoundaryKernel
import ABCFormal.MovingGreenBox
import ABCFormal.MovingGreenCap
import ABCFormal.ProfileStrongInputs

/-! The measured weak boundary jump for both preparations. The direct
boundary value remains continuous at the cap energy; replacing it by the
explicit density in a Fourier integral uses equality almost everywhere. -/
noncomputable section
namespace ABCFormal.MovingBoundary
open Complex Set Filter MeasureTheory MovingGreen ProfileModel ProfileEndpoint ProfileBox ProfileBasis
open scoped Topology Interval

theorem kernel_eq_ordered (B : Barrier) (q : ℝ) (p : ℂ) (f : ℝ→ℂ) (h x : ℝ) :
    kernel B q p f h x = ordered B q p f h x := rfl

private theorem axis_root {E : ℝ} (hE : 0≤E) : (Real.sqrt E : ℂ) = rootEnergy (E:ℂ) := by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hE,rootEnergy]; push_cast; rfl

private theorem aewell (B : Barrier) : ∀ᵐ x : ℝ ∂volume.restrict (Ioc 0 B.a), x∈Ico 0 B.a := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=0) (b:=B.a))]
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  exact ⟨hx.1.le,hx.2⟩

theorem boxed_jump_density (B : Barrier) (q h : ℝ) {w : ℝ→ℂ} (hw : IntegrableOn w (Ioc 0 B.a))
    {E : ℝ} (hE : 0<E) :
    (observed B q (boxInput B.a) w h (momentum true E 0) -
      observed B q (boxInput B.a) w h (momentum false E 0))/(2*(Real.pi:ℂ)*I) =
      ∫ x in Ioc 0 B.a, w x * (rootEnergy E*B.multiplier q x E) := by
  rw [observed_jump B q (boxInput_cont B.well_pos) hw,ite_eq_right (not_le.mpr hE)]
  apply integral_congr_ae
  filter_upwards [aewell B] with x hx
  rw [kernel_eq_ordered,kernel_eq_ordered,ordered_box B q _ h hx,ordered_box B q _ h hx]
  apply congrArg (w x * ·)
  let f := ProfileTransfer.neumann B.finite q
  let g := ProfileBasis.dirichlet B.finite q
  have h0 : ProfileEndpoint.jost f g B.a B.d 0 ≠ 0 := B.jost_physical_ne_zero q (by simp)
  have hδ := real_axis_nonzero f g B.width_pos.le (ProfileTransfer.neumann_initial B.finite q)
    (ProfileBasis.dirichlet_initial B.finite q) h0 hE.le
  have hs : (Real.sqrt E:ℂ)^2 = (E:ℂ) := by exact_mod_cast Real.sq_sqrt hE.le
  have hj := physical_jump f g B.width_pos.le (ProfileTransfer.neumann_initial B.finite q)
    (ProfileBasis.dirichlet_initial B.finite q) x (Real.sqrt E:ℂ) (hs ▸ hδ)
  have hjost : ProfileEndpoint.jost f g B.a B.d = B.jost q := rfl
  have hslope : ProfileEndpoint.slope f g B.a B.d = B.spatialSlope q := by
    funext p
    rfl
  change _ = (Real.sqrt E:ℂ)*B.multiplier q x ((Real.sqrt E:ℂ)^2) at hj
  simpa only [hjost,hslope,hs,←axis_root hE.le] using hj

theorem cap_jump_density (B : Barrier) {q E : ℝ} {e h : ℝ→ℝ} {w : ℝ→ℂ}
    (hw : IntegrableOn w (Ioc 0 B.a)) (hE : 0<E) (hne : e q≠E) (hh : 0<h q)
    (hr : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0) :
    (observed B q (capInput B e h q) w (h q) (momentum true E 0) -
      observed B q (capInput B e h q) w (h q) (momentum false E 0))/(2*(Real.pi:ℂ)*I) =
      ∫ x in Ioc 0 B.a, w x * (rootEnergy E*B.capMultiplier e h q x E) := by
  rw [observed_jump B q (capInput_cont B e h q) hw,ite_eq_right (not_le.mpr hE)]
  apply integral_congr_ae
  filter_upwards [aewell B] with x hx
  rw [kernel_eq_ordered,kernel_eq_ordered,ordered_cap B e h q x _ (by simpa using hh),
    ordered_cap B e h q x _ (by simpa using hh)]
  apply congrArg (w x * ·)
  have hs := Real.sq_sqrt hE.le
  have hR : (B.regular q).v (e q) (B.a+B.d) = -(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d) := by
    linear_combination hr
  have hj := B.cap_green_jump hx hh (by simpa only [hs] using hne : e q≠(Real.sqrt E)^2) hR
  change _ = (Real.sqrt E:ℂ)*B.capMultiplier e h q x ((Real.sqrt E:ℂ)^2) at hj
  simpa only [←Complex.ofReal_pow,hs,←axis_root hE.le] using hj

end ABCFormal.MovingBoundary
