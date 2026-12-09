import ABCFormal.ProfileModel
import ABCFormal.ProfileActionEndpoint

/-! Identification of the two coefficients in the late-envelope theorem
with the Green jump and the norm of the actual prepared Green residue. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open ProfileTransfer ProfileBasis ProfileBox Filter Set Complex
open scoped Topology Interval ComplexConjugate
variable (B : Barrier)
def jost (q : ℝ) := ProfileEndpoint.jost (neumann B.finite q) (dirichlet B.finite q) B.a B.d
def multiplier (q x : ℝ) := ProfileEndpoint.density (neumann B.finite q) (dirichlet B.finite q) B.a B.d x

theorem jost_zero (q : ℝ) : B.jost q 0 = (B.Fzero q:ℂ) := by
  have C := B.real_transfer.realC q 0
  have D := B.real_transfer.realD q 0
  simp only [map_zero] at C D
  have hc := conj_eq_iff_re.mp C.symm
  have hd := conj_eq_iff_re.mp D.symm
  simp only [transfer,entries,zero_pow (by decide : (2:ℕ)≠0)] at hc hd
  rw [jost,ProfileEndpoint.jost_zero,Fzero]
  simp only [transfer,entries,K,v,zero_pow (by decide : (2:ℕ)≠0),ofReal_add,ofReal_mul,hc,hd]
  ring

theorem boxed_tail_is_jump_norm (q : ℝ) :
    Real.sqrt (∫ x : ℝ in (0:ℝ)..B.a, ‖fourierLead (B.multiplier q x 0)‖^2) =
      B.tailNorm B.boxedSource q := by
  unfold multiplier
  rw [ProfileEndpoint.boxed_threshold_size]
  change _/(2*Real.sqrt Real.pi*‖B.jost q 0‖^2) = _
  rw [B.jost_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  dsimp [tailNorm,endpointWeight,boxedSource]
  ring

theorem jost_near (q : ℝ) {p : ℂ} (hp : p≠0) : B.wall q =ᶠ[𝓝 p] B.jost q :=
  (continuousAt_id.eventually_ne hp).mono fun _ hk =>
    ProfileEndpoint.regularWall_eq (neumann B.finite) (dirichlet B.finite) B.d B.a q hk

end ABCFormal.ProfileModel.Barrier
