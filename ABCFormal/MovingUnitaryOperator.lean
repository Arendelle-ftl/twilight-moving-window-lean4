import ABCFormal.ProfileModel
import Twilight.BoundedPerturbationClosure
import Twilight.FreeHalfLineSelfAdjoint
import Twilight.HalfLineCoercivity
import Mathlib.MeasureTheory.Function.Holder

/-! The Dirichlet Hamiltonian with the actual finite-piece profile.
The smooth Dirichlet graph is closed after adding the bounded multiplication
operator, so the realization has the same domain as the free Laplacian. -/

noncomputable section
open MeasureTheory Set Filter Twilight
open scoped ENNReal ContDiff
namespace ABCFormal.MovingEvolution
open ProfileModel (Barrier)

def profilePotential (B : Barrier) (q x : ℝ) : ℝ :=
  (Icc B.a (B.a + B.d)).indicator (fun y => q ^ 2 * B.U (y - B.a)) x

theorem profilePotential_nonneg (B : Barrier) (q x : ℝ) : 0 ≤ profilePotential B q x := by
  by_cases hx : x ∈ Icc B.a (B.a + B.d)
  · rw [profilePotential, indicator_of_mem hx]
    exact mul_nonneg (sq_nonneg q) (B.nonneg _ ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩)
  · simp [profilePotential, hx]

theorem profilePotential_essBounded (B : Barrier) (q : ℝ) :
    MemLp (fun x => (profilePotential B q x : ℂ)) ∞ halfLineMeasure := by
  obtain ⟨M, hM⟩ := B.bounded
  have hm : Measurable (profilePotential B q) :=
    (measurable_const.mul (B.finite.measurable.comp
      (measurable_id.sub measurable_const))).indicator measurableSet_Icc
  apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    (q ^ 2 * max 0 M)
  apply Eventually.of_forall
  intro x
  change ‖((profilePotential B q x : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (profilePotential_nonneg B q x)]
  by_cases hx : x ∈ Icc B.a (B.a + B.d)
  · rw [profilePotential, indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_left ((hM _ ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩).trans
      (le_max_right _ _)) (sq_nonneg _)
  · rw [profilePotential, indicator_of_notMem hx]
    exact mul_nonneg (sq_nonneg _) (le_max_left _ _)


/-- A family of real essentially bounded potentials. The parameter is retained
so that the same unitary construction applies to a varying barrier height. -/
structure DirichletFamily where
  value : ℝ → ℝ → ℝ
  bounded (q : ℝ) : MemLp (fun x => (value q x : ℂ)) ∞ halfLineMeasure

instance : Coe Barrier DirichletFamily :=
  ⟨fun B => ⟨profilePotential B, profilePotential_essBounded B⟩⟩

def DirichletFamily.fixed (V : ℝ → ℝ) (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) :
    DirichletFamily := ⟨fun _ => V, fun _ => hV⟩

def potentialMultiplier (B : DirichletFamily) (q : ℝ) : Lp ℂ ∞ halfLineMeasure :=
  (B.bounded q).toLp _

def halfLinePotential (B : DirichletFamily) (q : ℝ) : HalfLineSpace →L[ℂ] HalfLineSpace :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL halfLineMeasure ∞ 2 2 (potentialMultiplier B q)

theorem halfLinePotential_ae (B : DirichletFamily) (q : ℝ) (u : HalfLineSpace) :
    (halfLinePotential B q u : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun x => (B.value q x : ℂ) * u x := by
  have hm : (potentialMultiplier B q : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun x => (B.value q x : ℂ) := MemLp.coeFn_toLp _
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (potentialMultiplier B q) u, hm] with x hx hmx
  exact hx.trans (congrArg (· * u x) hmx)

theorem halfLinePotential_selfAdjoint (B : DirichletFamily) (q : ℝ) :
    IsSelfAdjoint (halfLinePotential B q) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [halfLinePotential_ae B q u, halfLinePotential_ae B q v] with x hu hv
  change @inner ℂ ℂ _ (halfLinePotential B q u x) (v x) =
    @inner ℂ ℂ _ (u x) (halfLinePotential B q v x)
  rw [hu, hv, RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

def halfLineCoreHamiltonian (B : DirichletFamily) (q : ℝ) : HalfLineSpace →ₗ.[ℂ] HalfLineSpace :=
  (halfLinePotential B q).toLinearMap +ᵥ dirichletCoreOperator

theorem halfLineCoreHamiltonian_spec (B : DirichletFamily) (q : ℝ)
    (phi : (halfLineCoreHamiltonian B q).domain) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f 0 = 0 ∧
      ((phi : HalfLineSpace) : ℝ → ℂ) =ᵐ[halfLineMeasure] f ∧
      (halfLineCoreHamiltonian B q phi : ℝ → ℂ) =ᵐ[halfLineMeasure]
        fun x => -deriv (deriv f) x + (B.value q x : ℂ) * f x := by
  obtain ⟨f, hf, hfc, h0, he, hd⟩ := dirichletCoreOperator_spec phi
  refine ⟨f, hf, hfc, h0, he, ?_⟩
  filter_upwards [Lp.coeFn_add (halfLinePotential B q phi) (dirichletCoreOperator phi),
    halfLinePotential_ae B q phi, he, hd] with x hs hp hphi hc
  change (halfLinePotential B q phi + dirichletCoreOperator phi : HalfLineSpace) x = _
  rw [hs]
  change halfLinePotential B q phi x + dirichletCoreOperator phi x = _
  rw [hp, hc, hphi, add_comm]

private theorem freeCore_eq : Twilight.halfLineCoreHamiltonian 0 0 = dirichletCoreOperator := by
  simp [Twilight.halfLineCoreHamiltonian, Twilight.halfLinePotential]

private theorem freeCore_closable : dirichletCoreOperator.IsClosable := by
  rw [← freeCore_eq]
  exact Twilight.halfLineCoreHamiltonian_closable 0 0

theorem halfLineCoreHamiltonian_closable (B : DirichletFamily) (q : ℝ) :
    (halfLineCoreHamiltonian B q).IsClosable :=
  boundedPerturbation_closable (halfLinePotential B q) dirichletCoreOperator freeCore_closable

def closedHalfLineHamiltonian (B : DirichletFamily) (q : ℝ) : HalfLineSpace →ₗ.[ℂ] HalfLineSpace :=
  (halfLineCoreHamiltonian B q).closure

theorem closedHalfLineHamiltonian_eq (B : DirichletFamily) (q : ℝ) :
    closedHalfLineHamiltonian B q =
      (halfLinePotential B q).toLinearMap +ᵥ Twilight.closedHalfLineHamiltonian 0 0 := by
  unfold Twilight.closedHalfLineHamiltonian
  rw [freeCore_eq]
  exact boundedPerturbation_closure _ _ freeCore_closable

theorem closedHalfLineHamiltonian_selfAdjoint (B : DirichletFamily) (q : ℝ) :
    IsSelfAdjoint (closedHalfLineHamiltonian B q) := by
  rw [closedHalfLineHamiltonian_eq]
  exact selfAdjoint_bounded_perturbation _ _
    (Twilight.closedFreeHalfLineHamiltonian_selfAdjoint 0) (halfLinePotential_selfAdjoint B q)

theorem closedHalfLineHamiltonian_dense_domain (B : DirichletFamily) (q : ℝ) :
    Dense ((closedHalfLineHamiltonian B q).domain : Set HalfLineSpace) :=
  (closedHalfLineHamiltonian_selfAdjoint B q).dense_domain

theorem closedHalfLineHamiltonian_closed (B : DirichletFamily) (q : ℝ) :
    (closedHalfLineHamiltonian B q).IsClosed :=
  (halfLineCoreHamiltonian_closable B q).closure_isClosed

theorem closedHalfLineHamiltonian_symmetric (B : DirichletFamily) (q : ℝ) :
    (closedHalfLineHamiltonian B q).IsFormalAdjoint (closedHalfLineHamiltonian B q) := by
  have h := LinearPMap.adjoint_isFormalAdjoint (closedHalfLineHamiltonian_dense_domain B q)
  rwa [LinearPMap.isSelfAdjoint_def.mp (closedHalfLineHamiltonian_selfAdjoint B q)] at h

end ABCFormal.MovingEvolution
