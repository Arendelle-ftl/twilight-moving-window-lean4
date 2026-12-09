import ABCFormal.MovingGreenInterior
import ABCFormal.MovingUnitaryCore
import TwilightExtensions.ExplicitGreenSource

/-! Green's identity on the half-line. Integration uses right derivatives,
so arbitrarily placed interfaces produce no unaccounted boundary terms. -/
noncomputable section
namespace ABCFormal.MovingGreen
open Twilight Complex Set Filter MeasureTheory ProfileTransfer ProfileBasis
open scoped Topology Interval ContDiff

private theorem remove_tail {G : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x, R ≤ x → G x = 0) :
    (∫ x in Ioi (0:ℝ), G x) = ∫ x in (0:ℝ)..R, G x := by
  rw [intervalIntegral.integral_of_le hR, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : 0 < x
  · by_cases hxR : x ≤ R
    · simp [hx,hxR]
    · simp [hx,hxR,h x (lt_of_not_ge hxR).le]
  · simp [hx]

theorem Forced.green_identity {V : ℝ→ℝ} {z : ℂ} {f : ℝ→ℂ} (u : Forced V z f)
    (h0 : u.y 0=0) {g : ℝ→ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hg0 : g 0=0)
    (hi : IntegrableOn (fun x => star (u.y x)*deriv (deriv g) x -
      star (((V x:ℂ)-z)*u.y x-f x)*g x) (Ioi 0)) :
    (∫ x in Ioi (0:ℝ), star (u.y x)*deriv (deriv g) x -
      star (((V x:ℂ)-z)*u.y x-f x)*g x) = 0 := by
  obtain ⟨R₀, hp₀, h₀⟩ := compactSource_exists_positive_cutoff hc
  obtain ⟨R₁, _, h₁⟩ := compactSource_exists_positive_cutoff hc.deriv
  obtain ⟨R₂, _, h₂⟩ := compactSource_exists_positive_cutoff hc.deriv.deriv
  let R := max R₀ (max R₁ R₂)
  have h₀' : R₀ ≤ R := le_max_left _ _
  have h₁' : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h₂' : R₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR : 0 ≤ R := hp₀.le.trans h₀'
  rw [remove_tail hR (fun x hx => by rw [h₀ x (h₀'.trans hx),h₂ x (h₂'.trans hx)]; simp)]
  have hg' := (contDiff_infty_iff_deriv.mp hg).2
  have hd (x : ℝ) (hx : x ∈ Ioo 0 R) :
      HasDerivWithinAt (fun y => star (u.y y)*deriv g y - star (u.v y)*g y)
        (star (u.y x)*deriv (deriv g) x-star (((V x:ℂ)-z)*u.y x-f x)*g x) (Ioi x) x := by
    have hs : HasDerivWithinAt (fun y => star (u.y y)) (star (u.v x)) (Ici x) x :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x (u.dy x hx.1.le)
    have ht : HasDerivWithinAt (fun y => star (u.v y)) (star (((V x:ℂ)-z)*u.y x-f x)) (Ici x) x :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x (u.dv x hx.1.le)
    apply (((hs.mul (hg'.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt).sub
      (ht.mul (hg.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)).mono Ioi_subset_Ici_self).congr_deriv
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR
    ((u.cy.star.mul hg'.continuous).sub (u.cv.star.mul hg.continuous)).continuousOn hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (hi.mono_set (fun _ h => h.1)))
  simpa [h₀ R h₀',h₁ R h₁',h0,hg0] using hI

/-- The closed Hamiltonian resolvent is determined by the constructed
forced solution. Equality of potentials is needed only almost everywhere. -/
theorem Forced.resolvent {B : ProfileModel.Barrier} {q : ℝ} {V : ℝ→ℝ} {z : ℂ}
    (hz : z.im ≠ 0) {f : ℝ→ℂ} (u : Forced V z f) (h0 : u.y 0=0)
    (hV : V =ᵐ[halfLineMeasure] MovingEvolution.profilePotential B q)
    (hu : MemLp u.y 2 halfLineMeasure) (hf : MemLp f 2 halfLineMeasure) :
    MovingEvolution.halfLineResolvent B q z hz (hf.toLp f) = hu.toLp u.y := by
  apply MovingEvolution.halfLineResolvent_eq_of_core_pairing
  intro phi
  obtain ⟨g,hg,hc,hg0,hphi,hH⟩ := MovingEvolution.halfLineCoreHamiltonian_spec B q phi
  let U := hu.toLp u.y
  let F := hf.toLp f
  let H := MovingEvolution.halfLineCoreHamiltonian B q phi
  let G := (phi : HalfLineSpace)
  let L := fun x => @inner ℂ ℂ _ ((z • U + F) x) (G x) - @inner ℂ ℂ _ (U x) (H x)
  let D := fun x => star (u.y x)*deriv (deriv g) x-star (((V x:ℂ)-z)*u.y x-f x)*g x
  have he : L =ᵐ[halfLineMeasure] D := by
    filter_upwards [Lp.coeFn_add (z • U) F,Lp.coeFn_smul z U,hu.coeFn_toLp,hf.coeFn_toLp,
      hphi,hH,hV] with x h₁ h₂ h₃ h₄ h₅ h₆ hv
    change @inner ℂ ℂ _ ((z • U + F) x) (G x) - @inner ℂ ℂ _ (U x) (H x) = _
    change (z • U + F) x = (z • U) x + F x at h₁
    change (z • U) x = z * U x at h₂
    change U x = u.y x at h₃
    change F x = f x at h₄
    change G x = g x at h₅
    change H x = _ at h₆
    rw [h₁,h₂,h₃,h₄,h₅,h₆]
    simp only [D,RCLike.inner_apply',star_mul,star_sub,Complex.star_def,
      map_add,map_mul,Complex.conj_ofReal,hv]
    ring
  have hI := (L2.integrable_inner (𝕜:=ℂ) (z • U + F) G).sub (L2.integrable_inner (𝕜:=ℂ) U H)
  apply sub_eq_zero.mp
  rw [L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner (𝕜:=ℂ) (z • U + F) G)
    (L2.integrable_inner (𝕜:=ℂ) U H),integral_congr_ae he]
  exact u.green_identity h0 hg hc hg0 (hI.congr he)

end ABCFormal.MovingGreen
