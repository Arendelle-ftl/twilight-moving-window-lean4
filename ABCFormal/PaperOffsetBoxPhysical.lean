import ABCFormal.PaperOffsetBoxStone
import ABCFormal.PaperEnergyTranslation

/-! The boxed survival amplitude in the original energy coordinate. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Complex Filter Twilight MovingEvolution Square
open scoped Topology

private theorem boxed_family_eq_shifted {s b q L : ℝ} (hL : 0<L) (hβ : b^2=q^2+s^2) :
    offsetFamily s b L = DirichletFamily.fixed (shiftedPotential s q L) (shiftedPotential_bounded s q L) := by
  have he := PaperOffsetColumns.potential_eq_shifted (s:=s) hL hβ
  unfold offsetFamily
  congr

/-- Survival at every real time for the normalized boxed mode and the
original potential with exterior floor −s². -/
theorem physical_boxed_survival {s b q L : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (hβ : b^2=q^2+s^2) (t : ℝ) :
    let B := DirichletFamily.fixed (PaperEnergyTranslation.physicalPotential s q L)
      (PaperEnergyTranslation.physical_bounded s q L)
    @inner ℂ _ _ boxVec (halfLineUnitaryEvolution B 0 t boxVec) =
      exp (I*(s:ℂ)^2*t)*fullFourier (fun z => energySqrt z*(2*survivalFactor s b L z)) t := by
  dsimp only
  rw [PaperEnergyTranslation.offset_unitary,inner_smul_right,←boxed_family_eq_shifted hL hβ,
    boxed_unitary_fourier hs hb hL]

/-- An explicit normalized survival matrix element for the original
potential 0, q², −s². The translation phase occurs in the actual unitary
operator, as well as in the Fourier integral. -/
theorem physical_boxed_endpoint {s q L : ℝ} (hs : 0≤s) (hq : 0<q) (hL : 0<L) :
    let b := Real.sqrt (q^2+s^2)
    let B := DirichletFamily.fixed (PaperEnergyTranslation.physicalPotential s q L)
      (PaperEnergyTranslation.physical_bounded s q L)
    ‖boxVec‖=1 ∧ fourierLead (2*survivalFactor s b L 0)≠0 ∧
      Tendsto (fun t : ℝ => t^(3/2:ℝ) • (exp (-(I*(s:ℂ)^2*t)) *
        @inner ℂ _ _ boxVec (halfLineUnitaryEvolution B 0 t boxVec))) atTop
        (𝓝 (fourierLead (2*survivalFactor s b L 0))) := by
  let b := Real.sqrt (q^2+s^2)
  have hb : 0<b := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hq) (sq_nonneg s))
  have b2 : b^2=q^2+s^2 := Real.sq_sqrt (by positivity)
  have fam := boxed_family_eq_shifted (s:=s) hL b2
  obtain ⟨hn,H⟩ := boxed_unitary_endpoint hs hb hL
  refine ⟨boxVec_normalized,hn,H.congr (fun t => ?_)⟩
  rw [PaperEnergyTranslation.offset_unitary,inner_smul_right,←fam,←mul_assoc,←exp_add]
  rw [show -(I*(s:ℂ)^2*t)+I*s^2*t=0 by ring,Complex.exp_zero,one_mul]

end ABCFormal.PaperOffset
