import ABCFormal.MovingUnitaryResolventAnalyticity

/-!
# Strong approximation by the actual Hamiltonian resolvent

The contractions `-i s (H-i s)⁻¹` converge strongly to the identity as the
positive real parameter tends to infinity. This is proved on the actual
Hamiltonian domain with a quantitative error and extended to every L² vector
using the previously proved density of that domain. No spectral theorem or
assumed spectral representation enters this argument.
-/

noncomputable section
open Filter
open scoped Topology
namespace ABCFormal.MovingEvolution
open Twilight
open ABCFormal.ProfileModel (Barrier)

/-- A bounded approximation to the identity constructed from the actual
resolvent, with value zero when `s = 0`. -/
def imaginaryResolventApproximation (barrier : DirichletFamily) (q s : ℝ) :
    HalfLineSpace →L[ℂ] HalfLineSpace :=
  (-(Complex.I * (s : ℂ))) • totalHalfLineResolvent barrier q (Complex.I * (s : ℂ))

theorem imaginaryResolventApproximation_norm_le (barrier : DirichletFamily) (q s : ℝ) :
    ‖imaginaryResolventApproximation barrier q s‖ ≤ 1 := by
  by_cases hs : s = 0
  · refine (ContinuousLinearMap.opNorm_smul_le (-(Complex.I * (s : ℂ)))
      (totalHalfLineResolvent barrier q (Complex.I * (s : ℂ)))).trans ?_
    simp [hs]
  have him : (Complex.I * (s : ℂ)).im = s := by simp
  have hnorm : ‖Complex.I * (s : ℂ)‖ = |s| := by simp
  calc
    _ ≤ ‖-(Complex.I * (s : ℂ))‖ *
        ‖totalHalfLineResolvent barrier q (Complex.I * (s : ℂ))‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ ‖-(Complex.I * (s : ℂ))‖ * (1 / |(Complex.I * (s : ℂ)).im|) :=
      mul_le_mul_of_nonneg_left (totalHalfLineResolvent_norm_le _ _ _) (norm_nonneg _)
    _ = 1 := by rw [norm_neg, hnorm, him]; field_simp

theorem imaginaryResolventApproximation_apply_norm_le (barrier : DirichletFamily) (q s : ℝ)
    (u : HalfLineSpace) :
    ‖imaginaryResolventApproximation barrier q s u‖ ≤ ‖u‖ := by
  calc
    _ ≤ ‖imaginaryResolventApproximation barrier q s‖ * ‖u‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right
      (imaginaryResolventApproximation_norm_le barrier q s) (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- The exact resolvent approximation error on the actual operator domain. -/
theorem imaginaryResolventApproximation_error (barrier : DirichletFamily) (q : ℝ) {s : ℝ}
    (hs : s ≠ 0) (u : (closedHalfLineHamiltonian barrier q).domain) :
    imaginaryResolventApproximation barrier q s (u : HalfLineSpace) -
        (u : HalfLineSpace) =
      -totalHalfLineResolvent barrier q (Complex.I * (s : ℂ))
        (closedHalfLineHamiltonian barrier q u) := by
  have hz : (Complex.I * (s : ℂ)).im ≠ 0 := by simpa using hs
  have hid := halfLineResolvent_unique barrier q (Complex.I * (s : ℂ)) hz
    (closedHalfLineHamiltonian barrier q u - (Complex.I * (s : ℂ)) • (u : HalfLineSpace))
    u rfl
  rw [map_sub, map_smul] at hid
  simp only [imaginaryResolventApproximation, smul_apply,
    totalHalfLineResolvent_of_nonreal barrier q _ hz, neg_smul,
    smul_apply]
  calc
    _ = -((Complex.I * (s : ℂ)) • halfLineResolvent barrier q _ hz (u : HalfLineSpace)) -
        (halfLineResolvent barrier q _ hz (closedHalfLineHamiltonian barrier q u) -
          (Complex.I * (s : ℂ)) • halfLineResolvent barrier q _ hz (u : HalfLineSpace)) :=
      congrArg (fun v : HalfLineSpace =>
        -((Complex.I * (s : ℂ)) • halfLineResolvent barrier q _ hz (u : HalfLineSpace)) - v)
          hid.symm
    _ = _ := by abel

/-- Quantitative strong approximation on `D(H)`. -/
theorem imaginaryResolventApproximation_error_norm_le (barrier : DirichletFamily) (q : ℝ) {s : ℝ}
    (hs : s ≠ 0) (u : (closedHalfLineHamiltonian barrier q).domain) :
    ‖imaginaryResolventApproximation barrier q s (u : HalfLineSpace) -
        (u : HalfLineSpace)‖ ≤
      ‖closedHalfLineHamiltonian barrier q u‖ / |s| := by
  rw [imaginaryResolventApproximation_error barrier q hs u, norm_neg]
  calc
    _ ≤ ‖totalHalfLineResolvent barrier q (Complex.I * (s : ℂ))‖ *
        ‖closedHalfLineHamiltonian barrier q u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 / |(Complex.I * (s : ℂ)).im|) *
        ‖closedHalfLineHamiltonian barrier q u‖ :=
      mul_le_mul_of_nonneg_right (totalHalfLineResolvent_norm_le _ _ _) (norm_nonneg _)
    _ = _ := by simp [div_eq_mul_inv, mul_comm]

theorem imaginaryResolventApproximation_tendsto_on_domain (barrier : DirichletFamily) (q : ℝ)
    (u : (closedHalfLineHamiltonian barrier q).domain) :
    Tendsto (fun s : ℝ => imaginaryResolventApproximation barrier q s (u : HalfLineSpace))
      atTop (𝓝 (u : HalfLineSpace)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun s : ℝ => ‖closedHalfLineHamiltonian barrier q u‖ / s)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simpa [abs_of_pos hs] using imaginaryResolventApproximation_error_norm_le barrier q hs.ne' u
  · exact tendsto_const_nhds.div_atTop tendsto_id

/-- Strong convergence on every vector of the actual half-line Hilbert space.
The input need not belong to the Hamiltonian domain. -/
theorem imaginaryResolventApproximation_tendsto (barrier : DirichletFamily) (q : ℝ) (u : HalfLineSpace) :
    Tendsto (fun s : ℝ => imaginaryResolventApproximation barrier q s u)
      atTop (𝓝 u) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨v, hv, huv⟩ := (closedHalfLineHamiltonian_dense_domain barrier q).exists_dist_lt
    u (show 0 < ε / 4 by positivity)
  let vd : (closedHalfLineHamiltonian barrier q).domain := ⟨v, hv⟩
  obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp
    (imaginaryResolventApproximation_tendsto_on_domain barrier q vd))
      (ε / 2) (by positivity)
  refine ⟨S, ?_⟩
  intro s hs
  have hnear : ‖u - v‖ < ε / 4 := by simpa [dist_eq_norm] using huv
  have hmid : ‖imaginaryResolventApproximation barrier q s v - v‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hS s hs
  rw [dist_eq_norm]
  calc
    _ = ‖imaginaryResolventApproximation barrier q s (u - v) +
        (imaginaryResolventApproximation barrier q s v - v) + (v - u)‖ := by
      congr 1
      rw [map_sub]
      abel
    _ ≤ ‖imaginaryResolventApproximation barrier q s (u - v)‖ +
        ‖imaginaryResolventApproximation barrier q s v - v‖ + ‖v - u‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖u - v‖ + ‖imaginaryResolventApproximation barrier q s v - v‖ + ‖v - u‖ :=
      add_le_add_left (add_le_add_left
        (imaginaryResolventApproximation_apply_norm_le barrier q s (u - v)) _) _
    _ < ε := by rw [norm_sub_rev v u]; linarith

/-- Both signs of the imaginary spectral parameter give the same strong
approximation. This filter formulation also handles sequences of cutoffs. -/
theorem imaginaryResolventApproximation_tendsto_of_abs
    {α : Type*} {l : Filter α} (barrier : DirichletFamily) (q : ℝ) (s : α → ℝ)
    (hs : Tendsto (fun a => |s a|) l atTop) (u : HalfLineSpace) :
    Tendsto (fun a => imaginaryResolventApproximation barrier q (s a) u) l (𝓝 u) := by
  have hdomain (v : (closedHalfLineHamiltonian barrier q).domain) :
      Tendsto (fun a => imaginaryResolventApproximation barrier q (s a) (v : HalfLineSpace))
        l (𝓝 (v : HalfLineSpace)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun a => ‖closedHalfLineHamiltonian barrier q v‖ / |s a|)
    · filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℝ))] with a ha
      exact imaginaryResolventApproximation_error_norm_le barrier q (abs_pos.mp ha) v
    · exact tendsto_const_nhds.div_atTop hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, hv, huv⟩ := (closedHalfLineHamiltonian_dense_domain barrier q).exists_dist_lt
    u (show 0 < ε / 4 by positivity)
  have hevent := (Metric.tendsto_nhds.mp (hdomain ⟨v, hv⟩))
    (ε / 2) (show 0 < ε / 2 by positivity)
  filter_upwards [hevent] with a ha
  have hnear : ‖u - v‖ < ε / 4 := by simpa [dist_eq_norm] using huv
  have hmid : ‖imaginaryResolventApproximation barrier q (s a) v - v‖ < ε / 2 := by
    simpa only [dist_eq_norm] using ha
  rw [dist_eq_norm]
  calc
    _ = ‖imaginaryResolventApproximation barrier q (s a) (u - v) +
        (imaginaryResolventApproximation barrier q (s a) v - v) + (v - u)‖ := by
      congr 1
      rw [map_sub]
      abel
    _ ≤ ‖imaginaryResolventApproximation barrier q (s a) (u - v)‖ +
        ‖imaginaryResolventApproximation barrier q (s a) v - v‖ + ‖v - u‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖u - v‖ + ‖imaginaryResolventApproximation barrier q (s a) v - v‖ + ‖v - u‖ :=
      add_le_add_left (add_le_add_left
        (imaginaryResolventApproximation_apply_norm_le barrier q (s a) (u - v)) _) _
    _ < ε := by rw [norm_sub_rev v u]; linarith

theorem imaginaryResolventApproximation_tendsto_atBot (barrier : DirichletFamily) (q : ℝ) (u : HalfLineSpace) :
    Tendsto (fun s : ℝ => imaginaryResolventApproximation barrier q s u)
      atBot (𝓝 u) :=
  imaginaryResolventApproximation_tendsto_of_abs barrier q id tendsto_abs_atBot_atTop u

end ABCFormal.MovingEvolution
