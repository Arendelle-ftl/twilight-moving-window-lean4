import ABCFormal.ProfileCapGreenJump
import ABCFormal.ProfileCapGreenModel
import ABCFormal.ProfileActionSource
import ABCFormal.ProfilePositiveThreshold

/-! The normalized physical cap Green jump agrees almost everywhere on the
entire real energy spectrum with the multiplier used by the Fourier theorem. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Complex MeasureTheory Set Filter ProfileBox ProfileTransfer ProfileBasis ProfileEndpoint ProfileCap ProfileWall
open scoped Topology Interval

theorem cap_green_jump (B : Barrier) {e h : ℝ → ℝ} {q x p : ℝ} (hx : x∈Ico 0 B.a)
    (hh : 0<h q) (he : e q≠p^2)
    (hR : (B.regular q).v (e q) (B.a+B.d) = -(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)) :
    (B.capGreen e h q x (p:ℂ)-B.capGreen e h q x (-(p:ℂ)))/(2*(Real.pi:ℂ)*I) =
      (p:ℂ)*sourceDensity (neumann B.finite q) (dirichlet B.finite q) B.a B.d x
        (fun z => sourceOverlap (B.regular q) (B.a+B.d) z (e q) (h q)/(Real.sqrt (B.capMass e h q):ℂ))
        ((p:ℂ)^2) := by
  let f := neumann B.finite q
  let g := dirichlet B.finite q
  have h0 : ProfileEndpoint.jost f g B.a B.d 0≠0 := by
    change B.jost q 0≠0
    rw [B.jost_zero]
    exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  have hD := real_axis_nonzero f g B.width_pos.le (neumann_initial B.finite q) (dirichlet_initial B.finite q)
    h0 (sq_nonneg p)
  rw [Complex.ofReal_pow,← pair f g B.a B.d (p:ℂ)] at hD
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hD
  have hHp : ProfileCapGreen.wall (B.regular q) (B.a+B.d) (p:ℂ)≠0 := by rw [full_wall]; exact h₁
  have hHm : ProfileCapGreen.wall (B.regular q) (B.a+B.d) (-(p:ℂ))≠0 := by rw [full_wall]; exact h₂
  have hj := ProfileCapGreen.projected_jump (n:=greenBasis B q) (u:=B.regular q)
    (show x∈Icc 0 (B.a+B.d) from ⟨hx.1,by linarith [hx.2,B.width_pos]⟩)
    (greenBasis_initial B q) (regular_wall B.finite B.well_pos q) hR (by simpa using hh)
    (show (e q:ℂ)≠(p:ℂ)^2 by exact_mod_cast he) hHp hHm
  rw [full_wall,full_wall, pair] at hj
  have hreg := (regular_well B.finite hx.2 q ((p:ℂ)^2)).1
  change (B.regular q).y _ x=_ at hreg
  rw [hreg] at hj
  have hc := congrArg (fun t : ℂ => t/(Real.sqrt (B.capMass e h q):ℂ)) hj
  convert hc using 1 <;> dsimp [capGreen,sourceDensity] <;> ring

theorem cap_green_jump_ae (B : Barrier) {e h : ℝ → ℝ} {q x : ℝ} (hx : x∈Ico 0 B.a)
    (hh : 0<h q)
    (hR : (B.regular q).v (e q) (B.a+B.d) = -(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)) :
    ∀ᵐ E : ℝ ∂volume, 0≤E →
      (B.capGreen e h q x (Real.sqrt E:ℂ)-B.capGreen e h q x (-(Real.sqrt E:ℂ)))/(2*(Real.pi:ℂ)*I) =
        (Real.sqrt E:ℂ)*sourceDensity (neumann B.finite q) (dirichlet B.finite q) B.a B.d x
        (fun z => sourceOverlap (B.regular q) (B.a+B.d) z (e q) (h q)/(Real.sqrt (B.capMass e h q):ℂ))
        (E:ℂ) := by
  have H : ∀ᵐ E : ℝ ∂volume, E≠e q := by simp [ae_iff]
  filter_upwards [H] with E hE hE'
  have hs := Real.sq_sqrt hE'
  simpa only [← Complex.ofReal_pow,hs] using B.cap_green_jump hx hh (by simpa only [hs] using hE.symm : e q≠(Real.sqrt E)^2) hR

end ABCFormal.ProfileModel.Barrier
