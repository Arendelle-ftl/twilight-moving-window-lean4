import ABCFormal.MovingHighStrip
import ABCFormal.MovingLow
import ABCFormal.MovingContourResidue

/-! Global one-pole geometry for an increasing finite barrier, and the exact
decomposition on the line at twice the ground-resonance energy width. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Set Filter Complex ProfileBox ProfileTransfer ProfileBasis ProfileEndpoint ProfilePoleCap MovingContour
open scoped Topology

/-- The first pole is simple and lies strictly inside the displaced energy
contour. The denominator is nonzero everywhere else in the infinite strip. -/
structure GroundStrip (B : ProfileModel.Barrier) (P : ℝ→ℂ) (q : ℝ) : Prop where
  momentum_pos : 0 < (P q).re
  energy_pos : 0 < ((P q)^2).re
  above_bottom : -(2*Gamma P q) < ((P q)^2).im
  below_axis : ((P q)^2).im < 0
  thin : 2*Gamma P q ≤ 1
  root : B.wall q (P q)=0
  simple : deriv (B.wall q) (P q)≠0
  only : ∀ z∈(Ici 0 ×ℂ Icc (-(2*Gamma P q)) 0), z≠(P q)^2 → B.energyDen q z≠0

theorem ground_strip_geometry (B : ProfileModel.Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) :
    ∀ᶠ q in atTop, B.GroundStrip P q := by
  let f := freq B.a
  have hf : 0<f := freq_pos B.well_pos
  have hwidth : 0<4*(freq B.a)^3/B.a := div_pos (mul_pos (by norm_num) (pow_pos hf 3)) B.well_pos
  obtain ⟨M,C,hM,hC,HH⟩ := MovingHigh.jost_strip B P _ hwidth hP.width
  have HL := (MovingLow.compact_strip B hP M).2
  have hE : Tendsto (fun q => ((P q)^2).re) atTop (𝓝 (f^2)) := by
    simpa only [f,Function.comp_def,← Complex.ofReal_pow,Complex.ofReal_re] using
      ((Complex.continuous_re.tendsto _).comp (hP.near.pow 2))
  have hG : Tendsto (fun q => 2*Gamma P q) atTop (𝓝 0) := by
    have h := (((Complex.continuous_im.tendsto _).comp (hP.near.pow 2)).const_mul (-2:ℝ)).const_mul (2:ℝ)
    simpa [Gamma,Function.comp_def,←Complex.ofReal_pow] using h
  obtain ⟨_,_,hs⟩ := hP.simple
  filter_upwards [HH,HL,hs,hE.eventually_const_lt (sq_pos_of_pos hf),hG.eventually_le_const zero_lt_one,
    B.K_top.eventually_ge_atTop 0] with q hHigh hLow hs hE hG hK
  have hIm := mul_neg_of_pos_of_neg hs.2.1 hs.2.2.1
  have him : ((P q)^2).im<0 := by rw [pow_two,Complex.mul_im];nlinarith only [hIm]
  refine ⟨hs.2.1,hE,by dsimp [Gamma];linarith,him,hG,hs.2.2.2.1,hs.2.2.2.2.1,?_⟩
  intro z hz hn
  have hzl : 0≤z.re := hz.1
  have hzi : -2*Gamma P q≤z.im := by simpa only [neg_mul] using hz.2.1
  have hza : z.im≤0 := hz.2.2
  have hp : B.jost q (rootEnergy z)≠0 ∧ B.jost q (-rootEnergy z)≠0 := by
    by_cases hlt : z.re≤M
    · have H := hLow z hzl hlt hzi hza
      exact ⟨fun h => hn (H.1 h),H.2⟩
    · have H := hHigh z (le_of_not_ge hlt) (by rw [abs_of_nonpos hza];linarith)
      have hden : 0<C*(1+B.K q/Real.sqrt z.re) := by positivity
      exact ⟨norm_pos_iff.mp ((one_div_pos.mpr hden).trans_le H.1),
        norm_pos_iff.mp ((one_div_pos.mpr hden).trans_le H.2)⟩
  have he := pair (neumann B.finite q) (dirichlet B.finite q) B.a B.d (rootEnergy z)
  change B.jost q (rootEnergy z)*B.jost q (-rootEnergy z)=B.energyDen q ((rootEnergy z)^2) at he
  rw [show (rootEnergy z)^2=z from Twilight.energySqrt_sq z] at he
  rw [←he];exact mul_ne_zero hp.1 hp.2

end ABCFormal.ProfileModel.Barrier
