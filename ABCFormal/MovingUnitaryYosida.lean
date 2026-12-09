import ABCFormal.MovingUnitaryResolventSymmetry
import ABCFormal.MovingUnitaryResolventApproximation

/-!
# Concrete bounded self-adjoint approximants of the half-line Hamiltonian

The approximants are defined from the actual resolvents, not from the candidate
Jost density. They can be exponentiated using the bounded-operator exponential.
-/

noncomputable section
namespace ABCFormal.MovingEvolution
open Twilight
open ABCFormal.ProfileModel (Barrier)

/-- Nonreal resolvents of the concrete Hamiltonian commute. -/
theorem halfLineResolvent_commute (barrier : DirichletFamily) (q : ℝ) (z w : ℂ)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    Commute (halfLineResolvent barrier q z hz) (halfLineResolvent barrier q w hw) := by
  by_cases hzw : z = w
  · subst w
    exact Commute.refl _
  have h := halfLineResolvent_identity barrier q z w hz hw
  have h' := halfLineResolvent_identity barrier q w z hw hz
  change halfLineResolvent barrier q z hz - halfLineResolvent barrier q w hw =
    (z - w) • (halfLineResolvent barrier q z hz * halfLineResolvent barrier q w hw) at h
  change halfLineResolvent barrier q w hw - halfLineResolvent barrier q z hz =
    (w - z) • (halfLineResolvent barrier q w hw * halfLineResolvent barrier q z hz) at h'
  have he : (z - w) •
      (halfLineResolvent barrier q z hz * halfLineResolvent barrier q w hw) =
    (z - w) •
      (halfLineResolvent barrier q w hw * halfLineResolvent barrier q z hz) := by
    rw [← h]
    have hm : w - z = -(z - w) := by ring
    have hneg (a : ℂ) (R : HalfLineSpace →L[ℂ] HalfLineSpace) : (-a) • R = -(a • R) := by
      apply ContinuousLinearMap.ext
      intro u
      exact neg_smul a (R u)
    rw [hm, hneg] at h'
    exact neg_injective (by simpa only [neg_sub] using h')
  apply ContinuousLinearMap.ext
  intro u
  exact smul_right_injective _ (sub_ne_zero.mpr hzw) (DFunLike.congr_fun he u)

private theorem imaginary_parameter_ne_zero {s : ℝ} (hs : s ≠ 0) :
    (Complex.I * (s : ℂ)).im ≠ 0 := by simpa using hs

private theorem negative_imaginary_parameter_ne_zero {s : ℝ} (hs : s ≠ 0) :
    (-Complex.I * (s : ℂ)).im ≠ 0 := by simpa using neg_ne_zero.mpr hs

/-- The bounded self-adjoint approximation `s² H/(H²+s²)`, defined without
assuming an unbounded functional calculus. -/
def yosidaHamiltonian (barrier : DirichletFamily) (q s : ℝ) (hs : s ≠ 0) : HalfLineSpace →L[ℂ] HalfLineSpace :=
  ((s ^ 2 / 2 : ℝ) : ℂ) •
    (halfLineResolvent barrier q (Complex.I * (s : ℂ)) (imaginary_parameter_ne_zero hs) +
      halfLineResolvent barrier q (-Complex.I * (s : ℂ))
        (negative_imaginary_parameter_ne_zero hs))

/-- The adjoint symmetry is inherited from the actual nonreal resolvents. -/
theorem yosidaHamiltonian_selfAdjoint (barrier : DirichletFamily) (q s : ℝ) (hs : s ≠ 0) :
    IsSelfAdjoint (yosidaHamiltonian barrier q s hs) := by
  change star (yosidaHamiltonian barrier q s hs) = yosidaHamiltonian barrier q s hs
  unfold yosidaHamiltonian
  rw [star_smul]
  have hc : star (((s ^ 2 / 2 : ℝ) : ℂ)) = ((s ^ 2 / 2 : ℝ) : ℂ) := by simp
  rw [hc]
  change _ • (ContinuousLinearMap.adjoint (_ + _)) = _
  rw [map_add]
  change ((s ^ 2 / 2 : ℝ) : ℂ) •
    (ContinuousLinearMap.adjoint _ + ContinuousLinearMap.adjoint _) = _
  rw [halfLineResolvent_adjoint, halfLineResolvent_adjoint]
  have hplus : star (Complex.I * (s : ℂ)) = -Complex.I * (s : ℂ) := by simp
  have hminus : star (-Complex.I * (s : ℂ)) = Complex.I * (s : ℂ) := by simp
  simp only [hplus, hminus]
  rw [add_comm]

/-- All bounded approximants commute with each other. -/
theorem yosidaHamiltonian_commute (barrier : DirichletFamily) (q s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    Commute (yosidaHamiltonian barrier q s hs) (yosidaHamiltonian barrier q t ht) := by
  unfold yosidaHamiltonian
  have hscaled {A D : HalfLineSpace →L[ℂ] HalfLineSpace} (a b : ℂ) (h : Commute A D) :
      Commute (a • A) (b • D) := by
    have hAD (u : HalfLineSpace) : A (D u) = D (A u) := DFunLike.congr_fun h.eq u
    apply ContinuousLinearMap.ext
    intro u
    change a • A (b • D u) = b • D (a • A u)
    rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      smul_smul, smul_smul, mul_comm a b, hAD]
  apply hscaled
  apply Commute.add_left
  · apply Commute.add_right <;> exact halfLineResolvent_commute barrier q _ _ _ _
  · apply Commute.add_right <;> exact halfLineResolvent_commute barrier q _ _ _ _

/-- Exact action of the bounded approximant on the actual Hamiltonian domain.
This identity is the link used to pass from resolvent approximation to
approximation of the unbounded generator. -/
theorem yosidaHamiltonian_apply_on_domain (barrier : DirichletFamily) (q s : ℝ) (hs : s ≠ 0)
    (u : (closedHalfLineHamiltonian barrier q).domain) :
    yosidaHamiltonian barrier q s hs (u : HalfLineSpace) =
      (1 / 2 : ℂ) • (imaginaryResolventApproximation barrier q s
        (closedHalfLineHamiltonian barrier q u) +
      imaginaryResolventApproximation barrier q (-s)
        (closedHalfLineHamiltonian barrier q u)) := by
  let R := halfLineResolvent barrier q (Complex.I * (s : ℂ)) (imaginary_parameter_ne_zero hs)
  let S := halfLineResolvent barrier q (-Complex.I * (s : ℂ))
    (negative_imaginary_parameter_ne_zero hs)
  have hp : R (closedHalfLineHamiltonian barrier q u) =
      (u : HalfLineSpace) + (Complex.I * (s : ℂ)) • R (u : HalfLineSpace) := by
    have h := halfLineResolvent_unique barrier q (Complex.I * (s : ℂ))
      (imaginary_parameter_ne_zero hs)
      (closedHalfLineHamiltonian barrier q u - (Complex.I * (s : ℂ)) • (u : HalfLineSpace))
      u rfl
    rw [map_sub, map_smul] at h
    exact sub_eq_iff_eq_add.mp h
  have hm : S (closedHalfLineHamiltonian barrier q u) =
      (u : HalfLineSpace) + (-Complex.I * (s : ℂ)) • S (u : HalfLineSpace) := by
    have h := halfLineResolvent_unique barrier q (-Complex.I * (s : ℂ))
      (negative_imaginary_parameter_ne_zero hs)
      (closedHalfLineHamiltonian barrier q u - (-Complex.I * (s : ℂ)) • (u : HalfLineSpace))
      u rfl
    rw [map_sub, map_smul] at h
    exact sub_eq_iff_eq_add.mp h
  unfold imaginaryResolventApproximation
  simp only [Complex.ofReal_neg, mul_neg, ← neg_mul]
  rw [totalHalfLineResolvent_of_nonreal barrier q _ (imaginary_parameter_ne_zero hs),
    totalHalfLineResolvent_of_nonreal barrier q _ (negative_imaginary_parameter_ne_zero hs)]
  unfold yosidaHamiltonian
  simp only [smul_apply, add_apply]
  change ((s ^ 2 / 2 : ℝ) : ℂ) • (R (u : HalfLineSpace) + S (u : HalfLineSpace)) =
    (1 / 2 : ℂ) • ((-Complex.I * (s : ℂ)) • R (closedHalfLineHamiltonian barrier q u) +
      (- -Complex.I * (s : ℂ)) • S (closedHalfLineHamiltonian barrier q u))
  rw [hp, hm]
  simp only [smul_add, smul_smul, neg_mul, neg_neg]
  have hi : Complex.I * (s : ℂ) * (Complex.I * (s : ℂ)) = -(s : ℂ) ^ 2 := by
    calc
      _ = (Complex.I * Complex.I) * (s : ℂ) ^ 2 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hi]
  push_cast
  match_scalars <;> ring_nf; simp [Complex.I_sq]; ring

/-- Positive integer approximants, avoiding a dependent proof in limit expressions. -/
def integerYosidaHamiltonian (barrier : DirichletFamily) (q : ℝ) (n : ℕ) : HalfLineSpace →L[ℂ] HalfLineSpace :=
  yosidaHamiltonian barrier q ((n : ℝ) + 1) (by positivity)

/-- The actual bounded generators converge strongly to `H` on its actual domain. -/
theorem yosidaHamiltonian_tendsto_on_domain (barrier : DirichletFamily) (q : ℝ)
    (u : (closedHalfLineHamiltonian barrier q).domain) :
    Filter.Tendsto (fun n : ℕ => integerYosidaHamiltonian barrier q n (u : HalfLineSpace))
      Filter.atTop (nhds (closedHalfLineHamiltonian barrier q u)) := by
  have hpos : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hneg : Filter.Tendsto (fun n : ℕ => -((n : ℝ) + 1)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hpos
  have hp := (imaginaryResolventApproximation_tendsto barrier q
    (closedHalfLineHamiltonian barrier q u)).comp hpos
  have hm := (imaginaryResolventApproximation_tendsto_atBot barrier q
    (closedHalfLineHamiltonian barrier q u)).comp hneg
  have h := (hp.add hm).const_smul (1 / 2 : ℂ)
  convert h using 1
  · funext n
    exact yosidaHamiltonian_apply_on_domain barrier q ((n : ℝ) + 1) (by positivity) u
  · congr 1
    module

/-- The integer approximants are self-adjoint. -/
theorem integerYosidaHamiltonian_selfAdjoint (barrier : DirichletFamily) (q : ℝ) (n : ℕ) :
    IsSelfAdjoint (integerYosidaHamiltonian barrier q n) :=
  yosidaHamiltonian_selfAdjoint barrier q ((n : ℝ) + 1) (by positivity)

/-- Uniform graph-norm control for the actual bounded generator sequence. -/
theorem integerYosidaHamiltonian_apply_norm_le_on_domain (barrier : DirichletFamily) (q : ℝ) (n : ℕ)
    (u : (closedHalfLineHamiltonian barrier q).domain) :
    ‖integerYosidaHamiltonian barrier q n (u : HalfLineSpace)‖ ≤
      ‖closedHalfLineHamiltonian barrier q u‖ := by
  rw [integerYosidaHamiltonian, yosidaHamiltonian_apply_on_domain]
  calc
    _ = (1 / 2 : ℝ) * ‖imaginaryResolventApproximation barrier q ((n : ℝ) + 1)
        (closedHalfLineHamiltonian barrier q u) +
      imaginaryResolventApproximation barrier q (-((n : ℝ) + 1))
        (closedHalfLineHamiltonian barrier q u)‖ := by rw [norm_smul]; norm_num
    _ ≤ (1 / 2 : ℝ) * (‖imaginaryResolventApproximation barrier q ((n : ℝ) + 1)
        (closedHalfLineHamiltonian barrier q u)‖ +
      ‖imaginaryResolventApproximation barrier q (-((n : ℝ) + 1))
        (closedHalfLineHamiltonian barrier q u)‖) := by
      gcongr
      exact norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (‖closedHalfLineHamiltonian barrier q u‖ +
      ‖closedHalfLineHamiltonian barrier q u‖) := by
      gcongr <;> exact imaginaryResolventApproximation_apply_norm_le barrier q _ _
    _ = _ := by ring

end ABCFormal.MovingEvolution
