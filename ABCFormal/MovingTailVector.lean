import ABCFormal.ProfileActionCapRay

/-! The threshold vector in the well and its exact spatial norm. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open ProfileTransfer Complex MeasureTheory ProfileEndpoint ProfileBasis ProfileBox ProfilePoleCap
open scoped Interval
variable (B : Barrier)

/-- The coefficient multiplying the real spatial function x at threshold. -/
def tailScalar (A : ℝ→ℝ→ℂ→ℂ) (q : ℝ) := fourierLead (A q 1 0)

theorem tail_vector {A : ℝ→ℝ→ℂ→ℂ} {J : ℝ→ℂ→ℂ} (q : ℝ)
    (hA : ∀ x, A q x 0=sourceDensity (neumann B.finite q) (dirichlet B.finite q)
      B.a B.d x (J q) 0) :
    ∀ x : ℝ, fourierLead (A q x 0)=tailScalar A q*(x:ℂ) := by
  intro x
  simp only [tailScalar,hA,sourceDensity,Square.well_zero,Square.h,ite_true,
    fourierLead,Complex.real_smul,Complex.ofReal_one,one_mul]
  ring

theorem tail_vector_norm {A : ℝ→ℝ→ℂ→ℂ} {J : ℝ→ℂ→ℂ} (q : ℝ)
    (hA : ∀ x : ℝ, fourierLead (A q x 0)=tailScalar A q*(x:ℂ))
    (hN : Real.sqrt (∫ x : ℝ in (0:ℝ)..B.a, ‖fourierLead (A q x 0)‖^2)=B.tailNorm J q) :
    B.tailNorm J q=‖tailScalar A q‖*size B.a 0 := by
  rw [←hN]
  simp only [hA,norm_mul,mul_pow,intervalIntegral.integral_const_mul,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),size,mode_zero]

theorem boxed_tail_vector (q : ℝ) :
    (∀ x : ℝ, fourierLead (B.multiplier q x 0)=tailScalar B.multiplier q*(x:ℂ)) ∧
    B.tailNorm B.boxedSource q=‖tailScalar B.multiplier q‖*size B.a 0 := by
  have h := B.tail_vector (A:=B.multiplier) (J:=fun _ => projection B.a) q (fun _ => rfl)
  exact ⟨h,B.tail_vector_norm q h (B.boxed_tail_is_jump_norm q)⟩

theorem capped_tail_vector (e h : ℝ→ℝ) (q : ℝ) :
    let A := B.capMultiplier e h
    (∀ x : ℝ, fourierLead (A q x 0)=tailScalar A q*(x:ℂ)) ∧
    B.tailNorm (B.capSource e h) q=‖tailScalar A q‖*size B.a 0 := by
  have H := B.tail_vector (A:=B.capMultiplier e h) (J:=B.capEnergy e h) q (fun _ => rfl)
  exact ⟨H,B.tail_vector_norm q H (B.cap_tail_is_fourier_norm e h q)⟩

end ABCFormal.ProfileModel.Barrier
