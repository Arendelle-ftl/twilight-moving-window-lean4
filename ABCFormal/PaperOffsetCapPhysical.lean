import ABCFormal.PaperOffsetCapStone
import ABCFormal.PaperEnergyTranslation

/-! The normalized eigenvector of the preparation Hamiltonian evolves under the
opened barrier with its original exterior potential -s². -/
noncomputable section
namespace ABCFormal.PaperOffset.CapSolve
open Set Filter MeasureTheory Complex Twilight CapWave MovingEvolution PaperEnergyTranslation
open scoped Topology

/-- The Hilbert vector in the Stone formula is the normalized eigenvector
of the capped preparation Hamiltonian, for each admissible width. -/
theorem vector_ground {s b L : ℝ} (hL : 0 ≤ L) (hq : Real.pi < capHeight s b)
    (hh : 0 < capK s b) :
    let a := capA s b
    let h := capK s b
    let f := vector L a h hL hh
    ‖f‖=1 ∧ (f,((a^2:ℝ):ℂ) • f) ∈ (plateauHamiltonian (capHeight s b)).graph := by
  let a := capA s b
  let h := capK s b
  let f₀ := (source_memLp hL hh a).toLp (source L a h)
  let N := (Real.sqrt (capNormSq a h):ℂ)
  obtain ⟨⟨u,hu,hn,hg⟩,_⟩ := cap_ground_realization hq
  have eq : vector L a h hL hh = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul N⁻¹ f₀,(source_memLp hL hh a).coeFn_toLp,hu] with x hx hs' hU
    change (N⁻¹ • f₀) x = _ at hx
    change f₀ x=source L a h x at hs'
    change u x=(capMode a h x:ℂ) at hU
    change (N⁻¹ • f₀) x = u x
    rw [hx,Pi.smul_apply,smul_eq_mul,hs',hU]
    exact (cap_source_normalized (q:=capHeight s b) hL x).symm
  change ‖vector L a h hL hh‖=1 ∧ _
  rw [eq]
  exact ⟨hn,hg⟩

theorem family_eq_shifted {s b L q : ℝ} (hL : 0≤L) (H : b^2=q^2+s^2) :
    family s b L = DirichletFamily.fixed (shiftedPotential s q L) (shiftedPotential_bounded s q L) := by
  have eq : potential s b L = shiftedPotential s q L := by
    funext x
    simp only [potential,ProfileTransfer.join,shiftedPotential]
    split_ifs <;> first | rfl | exact H | linarith
  unfold family
  congr

theorem capHeight_sq_add {s b : ℝ} (hs : 0≤s) (hb : s≤b) :
    b^2=(capHeight s b)^2+s^2 := by
  rw [capHeight,Real.sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ hs (hs.trans hb)).mpr hb))]
  ring

/-- The exact survival amplitude at every real time in the original
energy variable, including the phase from the lowered exterior floor. -/
theorem physical_capped_survival {s b L q a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (ha : 0<a) (hh : 0<h) (hN : 0<Real.sqrt (capNormSq a h))
    (hβ : b^2=q^2+s^2) (disp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a)
    (t : ℝ) :
    let f := vector L a h hL.le hh
    let H := DirichletFamily.fixed (physicalPotential s q L) (physical_bounded s q L)
    @inner ℂ HalfLineSpace _ f (halfLineUnitaryEvolution H 0 t f) =
      Complex.exp (I*(s:ℂ)^2*t) * fullFourier (fun z => energySqrt z*capSurvivalFactor s b L a h z) t := by
  dsimp only
  rw [offset_unitary,←family_eq_shifted hL.le hβ,inner_smul_right,capped_unitary_survival hs hb hL ha hh hN disp hm]

/-- The original-energy survival amplitude of the same ground vector.
This combines the unitary energy translation and the nonzero endpoint. -/
theorem physical_capped_endpoint {s L : ℝ} (hs : 0≤s) (hL : 0<L) :
    ∀ᶠ b : ℝ in atTop, ∃ hh : 0<capK s b,
      let q := capHeight s b
      let a := capA s b
      let h := capK s b
      let f := vector L a h hL.le hh
      let H := DirichletFamily.fixed (physicalPotential s q L) (physical_bounded s q L)
      let C := fourierLead (capSurvivalFactor s b L a h 0)
      ‖f‖ = 1 ∧ (f, ((a^2:ℝ):ℂ) • f) ∈ (plateauHamiltonian q).graph ∧
      C ≠ 0 ∧ Tendsto (fun t : ℝ => t^(3/2:ℝ) • (Complex.exp (-I*(s:ℂ)^2*t) *
        @inner ℂ HalfLineSpace _ f (halfLineUnitaryEvolution H 0 t f))) atTop (𝓝 C) := by
  filter_upwards [capped_unitary_endpoint hs hL,
    (OffsetBranch.physical_height_tendsto s).eventually_gt_atTop Real.pi,
    eventually_gt_atTop s] with b ep hq hb
  obtain ⟨hh,nz,lim⟩ := ep
  have H := capHeight_sq_add hs hb.le
  let f := vector L (capA s b) (capK s b) hL.le hh
  let q := capHeight s b
  obtain ⟨hn,hg⟩ := vector_ground hL.le hq hh
  refine ⟨hh,hn,hg,nz,lim.congr fun t => ?_⟩
  have shift := offset_unitary s q L t f
  rw [←family_eq_shifted hL.le H] at shift
  rw [show halfLineUnitaryEvolution (DirichletFamily.fixed (physicalPotential s q L) (physical_bounded s q L)) 0 t f = _ from shift,
    inner_smul_right,←mul_assoc,←Complex.exp_add]
  rw [show -I*(s:ℂ)^2*t+I*s^2*t=0 by ring,Complex.exp_zero,one_mul]

end ABCFormal.PaperOffset.CapSolve
