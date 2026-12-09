import ABCFormal.CapDoubleGreen

/-! The Green jump across all regions of the offset rectangle and the phase of
the physical Fourier integral whose lower limit is the exterior floor. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Complex Set MeasureTheory Filter CapWave Square
open scoped Topology

/-- The matched two-sheet Green kernel at any two locations in the well, the
barrier, or the semi-infinite exterior. -/
theorem matched_green_jump {s b L : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (p : ℝ) (X Y : CapSite) :
    (capGreen s b L ((p:ℂ)^2) p X Y - capGreen s b L ((p:ℂ)^2) (-p) X Y) /
      (2*(Real.pi:ℂ)*I) =
    (p:ℂ)*capRegularWave s b L ((p:ℂ)^2) X*capRegularWave s b L ((p:ℂ)^2) Y /
      ((Real.pi:ℂ)*delta s b L ((p:ℂ)^2)) := by
  let z := (p:ℂ)^2
  have hdet := determinant_pair s b L (show (p:ℂ)^2=z from rfl)
  have hn : delta s b L z ≠ 0 := by
    simpa [z, ← Complex.ofReal_pow] using delta_ne_real hs hb hL (sq_nonneg p)
  have hnd := mul_ne_zero_iff.mp (hdet ▸ hn)
  have hdiff : outgoingSlope s b L z p - outgoingSlope s b L z (-p) = 2*I*p/delta s b L z := by
    dsimp only [outgoingSlope]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]
    rw [div_sub_div _ _ hnd.1 hnd.2,hdet]
    congr 1
    linear_combination (2*I*p)*exit_wronskian s b L z
  have hnum : capGreen s b L z p X Y-capGreen s b L z (-p) X Y =
      (outgoingSlope s b L z p-outgoingSlope s b L z (-p))*
        capRegularWave s b L z X*capRegularWave s b L z Y := by
    unfold capGreen
    split <;> ring
  change (capGreen s b L z p X Y-capGreen s b L z (-p) X Y)/_ = _
  rw [hnum,hdiff]
  change _ = (p:ℂ)*capRegularWave s b L z X*capRegularWave s b L z Y/((Real.pi:ℂ)*delta s b L z)
  field_simp [hn,I_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Fourier transform in physical energy E, with rho written in the shifted
coordinate w = E + s². -/
def physicalFourier (s : ℝ) (ρ : ℂ → ℂ) (t : ℝ) :=
  ∫ E : ℝ in Ioi (-(s^2)), Complex.exp (-I*(E:ℂ)*t) * ρ ((E+s^2:ℝ):ℂ)

theorem physical_fourier_shift (s : ℝ) (ρ : ℂ → ℂ) (t : ℝ) :
    physicalFourier s ρ t =
    Complex.exp (I*(s:ℂ)^2*t) * fullFourier ρ t := by
  let f := fun w : ℝ => Complex.exp (-I*((w-s^2:ℝ):ℂ)*t)*ρ w
  have he := (measurePreserving_add_right volume (s^2)).setIntegral_preimage_emb
    (Homeomorph.addRight (s^2)).measurableEmbedding f (Ioi 0)
  have hs : (fun E : ℝ => E+s^2) ⁻¹' Ioi 0 = Ioi (-(s^2)) := by
    ext E
    change 0 < E+s^2 ↔ -(s^2) < E
    constructor <;> intro h <;> linarith
  rw [hs] at he
  have hide : physicalFourier s ρ t = ∫ w : ℝ in Ioi 0, f w := by
    simpa only [physicalFourier, f, add_sub_cancel_right] using he
  rw [hide,fullFourier, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w _
  dsimp [f]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Transfer a threshold limit to the unshifted physical energy variable. -/
theorem physical_endpoint {ρ : ℂ → ℂ} {C : ℂ}
    (h : Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier ρ t) atTop (𝓝 C)) (s : ℝ) :
    Tendsto (fun t : ℝ => t^(3/2:ℝ) •
      (Complex.exp (-(I*(s:ℂ)^2*t))*physicalFourier s ρ t)) atTop (𝓝 C) := by
  simpa only [physical_fourier_shift, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul] using h

end ABCFormal.PaperOffset
