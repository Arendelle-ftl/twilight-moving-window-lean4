import Twilight.BoundedPerturbationClosure
import Twilight.FreeHalfLineSelfAdjoint
import Twilight.HalfLineCoercivity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Unitary exponential flows and a vector-valued Duhamel estimate

These are bounded-operator results used to construct evolution by resolvent
regularisation. The norm estimate depends on the generator difference applied
to the input vector, rather than the norm of the generator difference.
-/

noncomputable section
namespace Twilight
open NormedSpace

local instance : NormedAlgebra ℚ (HalfLineSpace →L[ℂ] HalfLineSpace) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

def boundedHamiltonianFlow (A : HalfLineSpace →L[ℂ] HalfLineSpace) (t : ℝ) :
    HalfLineSpace →L[ℂ] HalfLineSpace :=
  exp (t • ((-Complex.I) • A))

set_option backward.isDefEq.respectTransparency false in
theorem boundedHamiltonianFlow_unitary
    {A : HalfLineSpace →L[ℂ] HalfLineSpace} (hA : IsSelfAdjoint A) (t : ℝ) :
    boundedHamiltonianFlow A t ∈ unitary (HalfLineSpace →L[ℂ] HalfLineSpace) := by
  apply exp_mem_unitary_of_mem_skewAdjoint (x := t • ((-Complex.I) • A))
  change star (t • ((-Complex.I) • A)) = -(t • ((-Complex.I) • A))
  have ht (X : HalfLineSpace →L[ℂ] HalfLineSpace) : t • X = (t : ℂ) • X := by
    apply ContinuousLinearMap.ext
    intro u
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) t (X u)
  have hadj : ContinuousLinearMap.adjoint A = A := hA.star_eq
  have adj (c : ℂ) (X : HalfLineSpace →L[ℂ] HalfLineSpace) :
      ContinuousLinearMap.adjoint (c • X) = (starRingEnd ℂ c) • ContinuousLinearMap.adjoint X :=
    map_smulₛₗ ContinuousLinearMap.adjoint c X
  calc
    _ = star ((t : ℂ) • ((-Complex.I) • A)) := congrArg star (ht _)
    _ = -((t : ℂ) • ((-Complex.I) • A)) := by
      change ContinuousLinearMap.adjoint ((t : ℂ) • ((-Complex.I) • A)) = _
      rw [adj, adj, hadj]
      apply ContinuousLinearMap.ext
      intro u
      change (starRingEnd ℂ (t:ℂ)) • ((starRingEnd ℂ (-Complex.I)) • A u) =
        -((t:ℂ) • ((-Complex.I) • A u))
      rw [map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, neg_smul, smul_neg, neg_neg]
    _ = _ := congrArg Neg.neg (ht _).symm

@[simp] theorem boundedHamiltonianFlow_zero (A : HalfLineSpace →L[ℂ] HalfLineSpace) :
    boundedHamiltonianFlow A 0 = 1 := by
  unfold boundedHamiltonianFlow
  exact (congrArg NormedSpace.exp (zero_smul ℝ ((-Complex.I) • A))).trans NormedSpace.exp_zero

theorem boundedHamiltonianFlow_norm
    {A : HalfLineSpace →L[ℂ] HalfLineSpace} (hA : IsSelfAdjoint A)
    (t : ℝ) (u : HalfLineSpace) : ‖boundedHamiltonianFlow A t u‖ = ‖u‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (boundedHamiltonianFlow_unitary hA t) u

/-- The exponential of a fixed bounded generator composes additively in time. -/
theorem boundedHamiltonianFlow_time_add (A : HalfLineSpace →L[ℂ] HalfLineSpace) (s t : ℝ) :
    boundedHamiltonianFlow A (s+t) = boundedHamiltonianFlow A s * boundedHamiltonianFlow A t := by
  let X := (-Complex.I) • A
  have comm : Commute (s • X) (t • X) := by
    change (s • X) * (t • X) = (t • X) * (s • X)
    apply ContinuousLinearMap.ext
    intro v
    change s • X (t • X v) = t • X (s • X v)
    rw [X.map_smul_of_tower t (X v), X.map_smul_of_tower s (X v)]
    exact smul_comm s t (X (X v))
  exact (congrArg NormedSpace.exp (add_smul s t X)).trans (exp_add_of_commute comm)

theorem boundedHamiltonianFlow_hasDerivAt
    (A : HalfLineSpace →L[ℂ] HalfLineSpace) (t : ℝ) :
    HasDerivAt (boundedHamiltonianFlow A)
      (boundedHamiltonianFlow A t * ((-Complex.I) • A)) t :=
  hasDerivAt_exp_smul_const ((-Complex.I) • A) t

theorem boundedHamiltonianFlow_apply_hasDerivAt
    (A : HalfLineSpace →L[ℂ] HalfLineSpace) (t : ℝ) (u : HalfLineSpace) :
    HasDerivAt (fun s : ℝ => boundedHamiltonianFlow A s u)
      (boundedHamiltonianFlow A t ((-Complex.I) • A u)) t := by
  have hd := ((ContinuousLinearMap.apply ℂ HalfLineSpace u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t (boundedHamiltonianFlow_hasDerivAt A t)
  simpa [Function.comp_def] using! hd

theorem boundedHamiltonianFlow_apply_deriv_norm
    {A : HalfLineSpace →L[ℂ] HalfLineSpace} (hA : IsSelfAdjoint A)
    (t : ℝ) (u : HalfLineSpace) :
    ‖deriv (fun s : ℝ => boundedHamiltonianFlow A s u) t‖ = ‖A u‖ := by
  rw [(boundedHamiltonianFlow_apply_hasDerivAt A t u).deriv,
    boundedHamiltonianFlow_norm hA, norm_smul]
  simp

theorem boundedHamiltonianFlow_apply_sub_le
    {A : HalfLineSpace →L[ℂ] HalfLineSpace} (hA : IsSelfAdjoint A)
    (s t : ℝ) (u : HalfLineSpace) :
    ‖boundedHamiltonianFlow A t u - boundedHamiltonianFlow A s u‖ ≤
      ‖A u‖ * |t - s| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.univ) (f := fun x : ℝ => boundedHamiltonianFlow A x u)
    (C := ‖A u‖)
    (fun x _ => (boundedHamiltonianFlow_apply_hasDerivAt A x u).differentiableAt)
    (fun x _ => (boundedHamiltonianFlow_apply_deriv_norm hA x u).le)
    convex_univ (Set.mem_univ s) (Set.mem_univ t)
  simpa using h

theorem boundedHamiltonianFlow_add_generators
    {A B : HalfLineSpace →L[ℂ] HalfLineSpace} (hAB : Commute A B) (t : ℝ) :
    boundedHamiltonianFlow (A + B) t =
      boundedHamiltonianFlow A t * boundedHamiltonianFlow B t := by
  unfold boundedHamiltonianFlow
  rw [smul_add, smul_add]
  apply exp_add_of_commute
  have hab (u : HalfLineSpace) : A (B u) = B (A u) := DFunLike.congr_fun hAB.eq u
  change (t • ((-Complex.I) • A)) * (t • ((-Complex.I) • B)) =
    (t • ((-Complex.I) • B)) * (t • ((-Complex.I) • A))
  apply ContinuousLinearMap.ext
  intro u
  change t • ((-Complex.I) • A (t • ((-Complex.I) • B u))) =
    t • ((-Complex.I) • B (t • ((-Complex.I) • A u)))
  simp only [ContinuousLinearMap.map_smul_of_tower, hab]

/-- Vector Duhamel bound for commuting self-adjoint bounded generators. -/
theorem boundedHamiltonianFlow_difference_le
    {A B : HalfLineSpace →L[ℂ] HalfLineSpace}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hAB : Commute A B)
    (t : ℝ) (u : HalfLineSpace) :
    ‖boundedHamiltonianFlow A t u - boundedHamiltonianFlow B t u‖ ≤
      ‖(A - B) u‖ * |t| := by
  have hBA : Commute B (A - B) := hAB.symm.sub_right (Commute.refl B)
  have hsum : B + (A - B) = A := by abel
  have hflow : boundedHamiltonianFlow A t =
      boundedHamiltonianFlow B t * boundedHamiltonianFlow (A - B) t := by
    simpa only [hsum] using boundedHamiltonianFlow_add_generators hBA t
  calc
    _ = ‖boundedHamiltonianFlow B t (boundedHamiltonianFlow (A - B) t u - u)‖ := by
      rw [map_sub]
      rw [hflow]
      rfl
    _ = ‖boundedHamiltonianFlow (A - B) t u - u‖ := boundedHamiltonianFlow_norm hB _ _
    _ ≤ ‖(A - B) u‖ * |t| := by
      have hdiff : IsSelfAdjoint (A - B) := by
        change ContinuousLinearMap.adjoint (A - B) = A - B
        rw [map_sub]
        exact congrArg₂ (· - ·) hA.star_eq hB.star_eq
      simpa using boundedHamiltonianFlow_apply_sub_le hdiff 0 t u

end Twilight
