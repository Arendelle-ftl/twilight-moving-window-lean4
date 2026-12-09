import TwilightExtensions.BoundedHamiltonianFlow
import ABCFormal.MovingUnitaryYosida

/-!
# The actual half-line evolution from commuting bounded approximants

The strong limit is constructed from the actual Hamiltonian resolvents.
Convergence is proved first on `D(H)` using a vector Duhamel estimate, then on
all of L² using density and unitarity. No spectral density is used to define
the evolution.
-/

noncomputable section
open Filter
open scoped Topology
namespace ABCFormal.MovingEvolution
open Twilight
open ABCFormal.ProfileModel (Barrier)

def integerYosidaFlow (barrier : DirichletFamily) (q : ℝ) (n : ℕ) (t : ℝ) :
    HalfLineSpace →L[ℂ] HalfLineSpace :=
  boundedHamiltonianFlow (integerYosidaHamiltonian barrier q n) t

theorem integerYosidaFlow_norm (barrier : DirichletFamily) (q : ℝ) (n : ℕ) (t : ℝ) (u : HalfLineSpace) :
    ‖integerYosidaFlow barrier q n t u‖ = ‖u‖ :=
  boundedHamiltonianFlow_norm (yosidaHamiltonian_selfAdjoint barrier q _ _) t u

theorem integerYosidaFlow_difference_le (barrier : DirichletFamily) (q : ℝ) (m n : ℕ) (t : ℝ)
    (u : HalfLineSpace) :
    ‖integerYosidaFlow barrier q m t u - integerYosidaFlow barrier q n t u‖ ≤
      ‖integerYosidaHamiltonian barrier q m u - integerYosidaHamiltonian barrier q n u‖ * |t| := by
  exact boundedHamiltonianFlow_difference_le
    (yosidaHamiltonian_selfAdjoint barrier q _ _) (yosidaHamiltonian_selfAdjoint barrier q _ _)
    (yosidaHamiltonian_commute barrier q _ _ _ _) t u

theorem integerYosidaFlow_cauchy_on_domain (barrier : DirichletFamily) (q t : ℝ)
    (u : (closedHalfLineHamiltonian barrier q).domain) :
    CauchySeq (fun n : ℕ => integerYosidaFlow barrier q n t (u : HalfLineSpace)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp
    (yosidaHamiltonian_tendsto_on_domain barrier q u).cauchySeq
      (ε / (|t| + 1)) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hd : ‖integerYosidaHamiltonian barrier q m (u : HalfLineSpace) -
      integerYosidaHamiltonian barrier q n (u : HalfLineSpace)‖ < ε / (|t| + 1) := by
    simpa only [dist_eq_norm] using hN m hm n hn
  rw [dist_eq_norm]
  calc
    _ ≤ ‖integerYosidaHamiltonian barrier q m (u : HalfLineSpace) -
        integerYosidaHamiltonian barrier q n (u : HalfLineSpace)‖ * |t| :=
      integerYosidaFlow_difference_le barrier q m n t _
    _ ≤ ‖integerYosidaHamiltonian barrier q m (u : HalfLineSpace) -
        integerYosidaHamiltonian barrier q n (u : HalfLineSpace)‖ * (|t| + 1) := by
      nlinarith [norm_nonneg (integerYosidaHamiltonian barrier q m (u : HalfLineSpace) -
        integerYosidaHamiltonian barrier q n (u : HalfLineSpace))]
    _ < ε := (lt_div_iff₀ (by positivity : 0 < |t| + 1)).mp hd

theorem integerYosidaFlow_cauchy (barrier : DirichletFamily) (q t : ℝ) (u : HalfLineSpace) :
    CauchySeq (fun n : ℕ => integerYosidaFlow barrier q n t u) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨v, hv, huv⟩ := (closedHalfLineHamiltonian_dense_domain barrier q).exists_dist_lt
    u (show 0 < ε / 8 by positivity)
  let vd : (closedHalfLineHamiltonian barrier q).domain := ⟨v, hv⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp
    (integerYosidaFlow_cauchy_on_domain barrier q t vd) (ε / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hnear : ‖u - v‖ < ε / 8 := by simpa [dist_eq_norm] using huv
  have hmid : ‖integerYosidaFlow barrier q m t v - integerYosidaFlow barrier q n t v‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hN m hm n hn
  rw [dist_eq_norm]
  calc
    _ = ‖integerYosidaFlow barrier q m t (u - v) +
        (integerYosidaFlow barrier q m t v - integerYosidaFlow barrier q n t v) +
        integerYosidaFlow barrier q n t (v - u)‖ := by
      congr 1
      simp only [map_sub]
      abel
    _ ≤ ‖integerYosidaFlow barrier q m t (u - v)‖ +
        ‖integerYosidaFlow barrier q m t v - integerYosidaFlow barrier q n t v‖ +
        ‖integerYosidaFlow barrier q n t (v - u)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by simp only [integerYosidaFlow_norm]; rw [norm_sub_rev v u]; linarith

theorem integerYosidaFlow_exists_limit (barrier : DirichletFamily) (q t : ℝ) (u : HalfLineSpace) :
    ∃ v : HalfLineSpace, Tendsto (fun n : ℕ => integerYosidaFlow barrier q n t u) atTop (𝓝 v) :=
  cauchySeq_tendsto_of_complete (integerYosidaFlow_cauchy barrier q t u)

def halfLineEvolutionVector (barrier : DirichletFamily) (q t : ℝ) (u : HalfLineSpace) : HalfLineSpace :=
  Classical.choose (integerYosidaFlow_exists_limit barrier q t u)

theorem integerYosidaFlow_tendsto (barrier : DirichletFamily) (q t : ℝ) (u : HalfLineSpace) :
    Tendsto (fun n : ℕ => integerYosidaFlow barrier q n t u)
      atTop (𝓝 (halfLineEvolutionVector barrier q t u)) :=
  Classical.choose_spec (integerYosidaFlow_exists_limit barrier q t u)

theorem halfLineEvolutionVector_norm (barrier : DirichletFamily) (q t : ℝ) (u : HalfLineSpace) :
    ‖halfLineEvolutionVector barrier q t u‖ = ‖u‖ := by
  have h := (integerYosidaFlow_tendsto barrier q t u).norm
  simp only [integerYosidaFlow_norm] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem halfLineEvolutionVector_add (barrier : DirichletFamily) (q t : ℝ) (u v : HalfLineSpace) :
    halfLineEvolutionVector barrier q t (u + v) =
      halfLineEvolutionVector barrier q t u + halfLineEvolutionVector barrier q t v := by
  have h := (integerYosidaFlow_tendsto barrier q t u).add (integerYosidaFlow_tendsto barrier q t v)
  have h' := integerYosidaFlow_tendsto barrier q t (u + v)
  simp only [map_add] at h'
  exact tendsto_nhds_unique h' h

theorem halfLineEvolutionVector_smul (barrier : DirichletFamily) (q t : ℝ) (c : ℂ) (u : HalfLineSpace) :
    halfLineEvolutionVector barrier q t (c • u) = c • halfLineEvolutionVector barrier q t u := by
  have h := (integerYosidaFlow_tendsto barrier q t u).const_smul c
  have h' := integerYosidaFlow_tendsto barrier q t (c • u)
  simp only [map_smul] at h'
  exact tendsto_nhds_unique h' h

/-- The strong resolvent-regularisation limit as a bounded linear operator on
the actual half-line Hilbert space. -/
def halfLineUnitaryEvolution (barrier : DirichletFamily) (q t : ℝ) : HalfLineSpace →L[ℂ] HalfLineSpace :=
  ({ toFun := halfLineEvolutionVector barrier q t
     map_add' := halfLineEvolutionVector_add barrier q t
     map_smul' := halfLineEvolutionVector_smul barrier q t } : HalfLineSpace →ₗ[ℂ] HalfLineSpace).mkContinuous
      1 (fun u => by simp [halfLineEvolutionVector_norm])

@[simp] theorem halfLineUnitaryEvolution_apply (barrier : DirichletFamily) (q t : ℝ) (u : HalfLineSpace) :
    halfLineUnitaryEvolution barrier q t u = halfLineEvolutionVector barrier q t u := rfl

theorem halfLineUnitaryEvolution_norm (barrier : DirichletFamily) (q t : ℝ) (u : HalfLineSpace) :
    ‖halfLineUnitaryEvolution barrier q t u‖ = ‖u‖ := halfLineEvolutionVector_norm barrier q t u

@[simp] theorem halfLineUnitaryEvolution_zero (barrier : DirichletFamily) (q : ℝ) :
    halfLineUnitaryEvolution barrier q 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  have h := integerYosidaFlow_tendsto barrier q 0 u
  simp only [integerYosidaFlow, boundedHamiltonianFlow_zero, one_apply_eq_self] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- On the actual operator domain, the strong limit has the same uniform
time Lipschitz bound as its bounded approximations. -/
theorem halfLineUnitaryEvolution_sub_le_on_domain (barrier : DirichletFamily) (q s t : ℝ)
    (u : (closedHalfLineHamiltonian barrier q).domain) :
    ‖halfLineUnitaryEvolution barrier q t (u : HalfLineSpace) -
      halfLineUnitaryEvolution barrier q s (u : HalfLineSpace)‖ ≤
        ‖closedHalfLineHamiltonian barrier q u‖ * |t - s| := by
  have hlim := ((integerYosidaFlow_tendsto barrier q t (u : HalfLineSpace)).sub
    (integerYosidaFlow_tendsto barrier q s (u : HalfLineSpace))).norm
  apply le_of_tendsto' hlim
  intro n
  exact (boundedHamiltonianFlow_apply_sub_le
    (integerYosidaHamiltonian_selfAdjoint barrier q n) s t (u : HalfLineSpace)).trans
      (mul_le_mul_of_nonneg_right
        (integerYosidaHamiltonian_apply_norm_le_on_domain barrier q n u) (abs_nonneg _))

/-- Strong continuity is proved for every L² vector, including vectors not
in the actual Hamiltonian domain. -/
theorem continuous_halfLineUnitaryEvolution_apply (barrier : DirichletFamily) (q : ℝ) (u : HalfLineSpace) :
    Continuous (fun t : ℝ => halfLineUnitaryEvolution barrier q t u) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨v, hv, huv⟩ := (closedHalfLineHamiltonian_dense_domain barrier q).exists_dist_lt
    u (show 0 < ε / 8 by positivity)
  let vd : (closedHalfLineHamiltonian barrier q).domain := ⟨v, hv⟩
  let C := ‖closedHalfLineHamiltonian barrier q vd‖
  have hC : 0 ≤ C := norm_nonneg _
  refine ⟨ε / (2 * (C + 1)), by positivity, ?_⟩
  intro t ht
  have hnear : ‖u - v‖ < ε / 8 := by simpa [dist_eq_norm] using huv
  have hdt : |t - t₀| < ε / (2 * (C + 1)) := by simpa [Real.dist_eq] using ht
  have hmid : ‖halfLineUnitaryEvolution barrier q t v -
      halfLineUnitaryEvolution barrier q t₀ v‖ < ε / 2 := by
    have hh := halfLineUnitaryEvolution_sub_le_on_domain barrier q t₀ t vd
    have hprod : (2 * (C + 1)) * |t - t₀| < ε := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hdt
      nlinarith
    change ‖halfLineUnitaryEvolution barrier q t v - halfLineUnitaryEvolution barrier q t₀ v‖ ≤
      C * |t - t₀| at hh
    nlinarith [abs_nonneg (t - t₀)]
  rw [dist_eq_norm]
  calc
    _ = ‖halfLineUnitaryEvolution barrier q t (u - v) +
        (halfLineUnitaryEvolution barrier q t v - halfLineUnitaryEvolution barrier q t₀ v) +
        halfLineUnitaryEvolution barrier q t₀ (v - u)‖ := by
      congr 1
      simp only [map_sub]
      abel
    _ ≤ ‖halfLineUnitaryEvolution barrier q t (u - v)‖ +
        ‖halfLineUnitaryEvolution barrier q t v - halfLineUnitaryEvolution barrier q t₀ v‖ +
        ‖halfLineUnitaryEvolution barrier q t₀ (v - u)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by simp only [halfLineUnitaryEvolution_norm]; rw [norm_sub_rev v u]; linarith

end ABCFormal.MovingEvolution
