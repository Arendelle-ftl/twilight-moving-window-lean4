import TwilightExtensions.BoundedHamiltonianFlow
import ABCFormal.MovingUnitaryYosida
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generator identification for the strong limit of the concrete Yosida flows

These lemmas identify the unbounded generator once the strong limit of the
explicit bounded flows has been constructed. The actual limit is instantiated
in the evolution module; no candidate density integral is used as a definition
of the physical evolution.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace ABCFormal.MovingEvolution
open Twilight
open ABCFormal.ProfileModel (Barrier)

theorem tendsto_apply_of_strong_isometries
    {α : Type*} {l : Filter α}
    (V : α → HalfLineSpace →L[ℂ] HalfLineSpace)
    (W : HalfLineSpace →L[ℂ] HalfLineSpace)
    (hiso : ∀ a v, ‖V a v‖ = ‖v‖)
    (hstrong : ∀ v, Tendsto (fun a => V a v) l (𝓝 (W v)))
    {v : α → HalfLineSpace} {w : HalfLineSpace}
    (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun a => V a (v a)) l (𝓝 (W w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsmall : Tendsto (fun a => ‖v a - w‖ + ‖V a w - W w‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (hstrong w))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun a => ?_) hsmall
  calc
    _ = ‖V a (v a - w) + (V a w - W w)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖V a (v a - w)‖ + ‖V a w - W w‖ := norm_add_le _ _
    _ = _ := by rw [hiso]

/-- The exact vector integral equation for a strong limit of the concrete
Yosida flows. Dominated convergence uses the proved graph-norm bound. -/
theorem strongYosidaFlow_integral_equation
    (barrier : DirichletFamily) (q : ℝ) (U : ℝ → HalfLineSpace →L[ℂ] HalfLineSpace)
    (hstrong : ∀ t v, Tendsto (fun n : ℕ =>
      boundedHamiltonianFlow (integerYosidaHamiltonian barrier q n) t v)
        atTop (𝓝 (U t v)))
    (u : (closedHalfLineHamiltonian barrier q).domain) (t : ℝ) :
    U t (u : HalfLineSpace) - (u : HalfLineSpace) =
      ∫ s in (0 : ℝ)..t, U s ((-Complex.I) • closedHalfLineHamiltonian barrier q u) := by
  let F : ℕ → ℝ → HalfLineSpace := fun n s =>
    boundedHamiltonianFlow (integerYosidaHamiltonian barrier q n) s
      ((-Complex.I) • integerYosidaHamiltonian barrier q n (u : HalfLineSpace))
  have hFc (n : ℕ) : Continuous (F n) := by
    apply continuous_iff_continuousAt.mpr
    exact fun s => (boundedHamiltonianFlow_apply_hasDerivAt _ s _).continuousAt
  have hbound (n : ℕ) (s : ℝ) : ‖F n s‖ ≤ ‖closedHalfLineHamiltonian barrier q u‖ := by
    dsimp [F]
    rw [boundedHamiltonianFlow_norm (integerYosidaHamiltonian_selfAdjoint barrier q n),
      norm_smul]
    simpa using integerYosidaHamiltonian_apply_norm_le_on_domain barrier q n u
  have hF_lim (s : ℝ) : Tendsto (fun n : ℕ => F n s) atTop
      (𝓝 (U s ((-Complex.I) • closedHalfLineHamiltonian barrier q u))) := by
    exact tendsto_apply_of_strong_isometries
      (fun n => boundedHamiltonianFlow (integerYosidaHamiltonian barrier q n) s) (U s)
      (fun n v => boundedHamiltonianFlow_norm
        (integerYosidaHamiltonian_selfAdjoint barrier q n) s v)
      (hstrong s) ((yosidaHamiltonian_tendsto_on_domain barrier q u).const_smul (-Complex.I))
  have hDCT : Tendsto (fun n : ℕ => ∫ s in (0 : ℝ)..t, F n s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t,
        U s ((-Complex.I) • closedHalfLineHamiltonian barrier q u))) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => ‖closedHalfLineHamiltonian barrier q u‖)
      (Eventually.of_forall fun n => (hFc n).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun s _ => hbound n s)
      intervalIntegrable_const (ae_of_all _ fun s _ => hF_lim s)
  have hFTC (n : ℕ) : (∫ s in (0 : ℝ)..t, F n s) =
      boundedHamiltonianFlow (integerYosidaHamiltonian barrier q n) t (u : HalfLineSpace) -
        (u : HalfLineSpace) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => boundedHamiltonianFlow_apply_hasDerivAt
        (integerYosidaHamiltonian barrier q n) s (u : HalfLineSpace))
      ((hFc n).intervalIntegrable 0 t)
    simpa [F] using h
  exact tendsto_nhds_unique ((hstrong t (u : HalfLineSpace)).sub_const (u : HalfLineSpace))
    (by simpa only [hFTC] using hDCT)

/-- Strong differentiability on the actual Hamiltonian domain follows from
the integral equation and strong continuity, with its actual generator. -/
theorem strongYosidaFlow_hasDerivAt
    (barrier : DirichletFamily) (q : ℝ) (U : ℝ → HalfLineSpace →L[ℂ] HalfLineSpace)
    (hstrong : ∀ t v, Tendsto (fun n : ℕ =>
      boundedHamiltonianFlow (integerYosidaHamiltonian barrier q n) t v)
        atTop (𝓝 (U t v)))
    (hcontinuous : ∀ v, Continuous (fun t => U t v))
    (u : (closedHalfLineHamiltonian barrier q).domain) (t : ℝ) :
    HasDerivAt (fun s => U s (u : HalfLineSpace))
      (U t ((-Complex.I) • closedHalfLineHamiltonian barrier q u)) t := by
  have hc := hcontinuous ((-Complex.I) • closedHalfLineHamiltonian barrier q u)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (a := 0) (b := t))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have heq : (fun s => U s (u : HalfLineSpace)) =
      (fun s => (u : HalfLineSpace) +
        ∫ r in (0 : ℝ)..s, U r ((-Complex.I) • closedHalfLineHamiltonian barrier q u)) := by
    funext s
    have h := strongYosidaFlow_integral_equation barrier q U hstrong u s
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  rw [heq]
  simpa using hd.const_add (u : HalfLineSpace)

end ABCFormal.MovingEvolution
