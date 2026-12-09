import ABCFormal.MovingUnitaryDampedStone

/-! Undamped Stone inversion for arbitrary L² input and detector vectors.
Only the locally bounded boundary limit of the two resolvents and L¹ of
the limiting scalar density occur in the hypotheses. -/
noncomputable section
open Twilight MeasureTheory Filter
open scoped Topology FourierTransform
namespace ABCFormal.MovingEvolution
open ProfileModel (Barrier)

def stoneHeight (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹

theorem stoneHeight_pos (j : ℕ) : 0 < stoneHeight j := by unfold stoneHeight; positivity

theorem stoneHeight_zero : Tendsto stoneHeight atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

def scalarJump (B : DirichletFamily) (q : ℝ) (f g : HalfLineSpace) (E η : ℝ) : ℂ :=
  @inner ℂ _ _ g (actualResolventJump B q E η f)

/-- The real energy integral is equal to the actual unitary matrix element,
for every real time. A boundary bound is required on each compact energy
interval only. The source and detector can be arbitrary half-line L² vectors. -/
theorem evolution_eq_boundary_jump (B : DirichletFamily) (q : ℝ) (f g : HalfLineSpace)
    (J : ℝ → ℂ) (hJ : Integrable J)
    (hcompact : ∀ R : ℝ, ∃ M : ℝ, ∀ᶠ j in atTop,
      ∀ E : ℝ, |E| ≤ R → ‖scalarJump B q f g E (stoneHeight j)‖ ≤ M)
    (hboundary : ∀ E : ℝ, Tendsto (fun j => scalarJump B q f g E (stoneHeight j))
      atTop (𝓝 (J E))) (t : ℝ) :
    @inner ℂ _ _ g (halfLineUnitaryEvolution B q t f) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ E : ℝ, Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) * J E :=
  AbstractStone.evolution_eq_boundary_jump (profileGenerated B q) f g stoneHeight stoneHeight_pos
    stoneHeight_zero J hJ hcompact hboundary t

end ABCFormal.MovingEvolution
