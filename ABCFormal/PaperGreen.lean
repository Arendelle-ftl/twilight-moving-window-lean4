import ABCFormal.PaperGreenAlgebra
import ABCFormal.ProfileCapGreen
import ABCFormal.MovingUnitaryOperator

/-! The Dirichlet realization for a real bounded multiplication potential,
and the pointwise Green jump for transfer columns across finite interfaces. -/

noncomputable section
namespace ABCFormal.PaperGreen
open Complex MeasureTheory Set Filter Twilight ProfileBasis ProfileTransfer ProfileCapGreen
open scoped Topology ComplexConjugate ENNReal

/-- Bounded multiplication on the Dirichlet half-line Hilbert space. -/
def potential (V : ℝ → ℝ) (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) :
    HalfLineSpace →L[ℂ] HalfLineSpace :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL halfLineMeasure ∞ 2 2 (hV.toLp _)

theorem potential_ae (V : ℝ → ℝ) (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure)
    (u : HalfLineSpace) :
    (potential V hV u : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => (V x : ℂ) * u x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hV.toLp _) u,
    hV.coeFn_toLp] with x hprod hrep
  exact hprod.trans (congrArg (· * u x) hrep)

theorem potential_selfAdjoint (V : ℝ → ℝ)
    (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) :
    IsSelfAdjoint (potential V hV) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potential_ae V hV u, potential_ae V hV v] with x hu hv
  change @inner ℂ ℂ _ (potential V hV u x) (v x) =
    @inner ℂ ℂ _ (u x) (potential V hV v x)
  rw [hu, hv, RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

/-- The domain is the graph domain of the free Dirichlet operator. Its smooth
core is given by restrictions of smooth compactly supported functions on ℝ
whose value vanishes at zero. -/
def hamiltonian (V : ℝ → ℝ) (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) :
    HalfLineSpace →ₗ.[ℂ] HalfLineSpace :=
  (potential V hV).toLinearMap +ᵥ Twilight.closedHalfLineHamiltonian 0 0

theorem hamiltonian_selfAdjoint (V : ℝ → ℝ)
    (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) :
    IsSelfAdjoint (hamiltonian V hV) :=
  selfAdjoint_bounded_perturbation _ _ (closedFreeHalfLineHamiltonian_selfAdjoint 0)
    (potential_selfAdjoint V hV)

theorem hamiltonian_eq_closure (V : ℝ → ℝ)
    (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) :
    hamiltonian V hV = ((potential V hV).toLinearMap +ᵥ dirichletCoreOperator).closure := by
  have hfree : Twilight.halfLineCoreHamiltonian 0 0 = dirichletCoreOperator := by
    simp [Twilight.halfLineCoreHamiltonian, Twilight.halfLinePotential]
  have hclosable : dirichletCoreOperator.IsClosable := by
    rw [← hfree]
    exact Twilight.halfLineCoreHamiltonian_closable 0 0
  unfold hamiltonian Twilight.closedHalfLineHamiltonian
  rw [hfree]
  exact (boundedPerturbation_closure _ _ hclosable).symm

theorem hamiltonian_nonnegative (V : ℝ → ℝ)
    (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure)
    (hpos : ∀ᵐ x ∂halfLineMeasure, 0 ≤ V x) (u : (hamiltonian V hV).domain) :
    0 ≤ Complex.re (@inner ℂ HalfLineSpace _ u (hamiltonian V hV u)) := by
  have hmult : 0 ≤ Complex.re (@inner ℂ HalfLineSpace _ u (potential V hV u)) := by
    rw [L2.inner_def]
    change 0 ≤ (RCLike.re : ℂ → ℝ) _
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) (u : HalfLineSpace) (potential V hV u))]
    apply integral_nonneg_of_ae
    filter_upwards [potential_ae V hV u, hpos] with x hx hnonneg
    change 0 ≤ (@inner ℂ ℂ _ ((u : HalfLineSpace) x) ((potential V hV u) x)).re
    rw [hx, RCLike.inner_apply']
    have hprod : conj ((u : HalfLineSpace) x) * ((V x : ℂ) * (u : HalfLineSpace) x) =
        (V x : ℂ) * (Complex.normSq ((u : HalfLineSpace) x) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    rw [hprod, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg hnonneg (Complex.normSq_nonneg _)
  change 0 ≤ Complex.re (@inner ℂ HalfLineSpace _ u
    (potential V hV u + Twilight.closedHalfLineHamiltonian 0 0 u))
  rw [inner_add_right, Complex.add_re]
  exact add_nonneg hmult (closedHalfLineHamiltonian_nonneg 0 0 u)

/-- The exit-normalized ordered kernel, before multiplication by the pole
or threshold asymptotic factors. -/
def kernel {V : ℝ → ℝ} (n s : Column V) (b : ℝ) (p : ℂ) (x y : ℝ) : ℂ :=
  s.y (p^2) (min x y) * (outgoing n s b p).y (max x y) / wall s b p

/-- Wronskian normalization at every nonnegative spatial point, including
interfaces where the second derivative may jump. -/
theorem outgoing_wronskian {V : ℝ → ℝ} {n s : Column V} (b : ℝ) (p : ℂ)
    (hn : ∀ z, n.y z 0 = 1 ∧ n.v z 0 = 0)
    (hs : ∀ z, s.y z 0 = 0 ∧ s.v z 0 = 1) {x : ℝ} (hx : 0 ≤ x) :
    wedge (outgoing n s b p) (state s (p^2)) x = wall s b p := by
  rw [wedge_constant _ _ hx]
  simp [wedge, outgoing, state, (hn _).1, (hs _).1, (hs _).2]

private theorem real_exit {V : ℝ → ℝ} {n s : Column V} {b : ℝ} (hb : 0 ≤ b)
    (hn : ∀ z, n.y z 0 = 1 ∧ n.v z 0 = 0)
    (hs : ∀ z, s.y z 0 = 0 ∧ s.v z 0 = 1) (t : ℝ) :
    let z := (t:ℂ)^2
    n.y z b * s.v z b - n.v z b * s.y z b = 1 ∧
      conj (s.y z b) = s.y z b ∧ conj (s.v z b) = s.v z b := by
  have T := realTransfer (fun _ : ℝ => n) (fun _ : ℝ => s) (fun _ => hn) (fun _ => hs) hb
  have W := wedge_constant (state n ((t:ℂ)^2)) (state s ((t:ℂ)^2)) hb
  refine ⟨?_, ?_, ?_⟩
  · simpa [wedge,state,(hn _).1,(hn _).2,(hs _).1,(hs _).2] using W
  · simpa only [entries,Complex.conj_ofReal] using (T.realB 0 (t:ℂ)).symm
  · simpa only [entries,Complex.conj_ofReal] using (T.realD 0 (t:ℂ)).symm

theorem kernel_jump {V : ℝ → ℝ} {n s : Column V} {b : ℝ} (hb : 0 ≤ b)
    (hn : ∀ z, n.y z 0 = 1 ∧ n.v z 0 = 0)
    (hs : ∀ z, s.y z 0 = 0 ∧ s.v z 0 = 1) {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    (kernel n s b (t : ℂ) x y - kernel n s b (-(t : ℂ)) x y) / (2*(Real.pi:ℂ)*I) =
      (t : ℂ)*s.y ((t:ℂ)^2) x*s.y ((t:ℂ)^2) y /
        ((Real.pi:ℂ)*wall s b (t:ℂ)*wall s b (-(t:ℂ))) := by
  obtain ⟨hw, hy, hv⟩ := real_exit hb hn hs t
  simpa only [kernel,outgoing,wall,ProfileCapGreen.originSlope,
    PaperGreenAlgebra.ordered,PaperGreenAlgebra.F,PaperGreenAlgebra.H,neg_sq] using
    PaperGreenAlgebra.jump (n.y ((t:ℂ)^2)) (s.y ((t:ℂ)^2))
      (n.v ((t:ℂ)^2) b) (s.v ((t:ℂ)^2) b) b hw hy hv ht x y

/-- Construction of both fundamental columns and their pointwise jump
from the profile alone. The exit parameter is arbitrary. Taking V=0 beyond
the exit gives the scattering kernel. -/
theorem finite_profile_jump {V : ℝ → ℝ} (hV : FiniteProfile V) {b : ℝ} (hb : 0 ≤ b) :
    ∃ n s : Column V,
      (∀ z, n.y z 0 = 1 ∧ n.v z 0 = 0) ∧ (∀ z, s.y z 0 = 0 ∧ s.v z 0 = 1) ∧
      ∀ t : ℝ, t ≠ 0 → ∀ x y : ℝ,
        (kernel n s b (t : ℂ) x y - kernel n s b (-(t : ℂ)) x y) / (2*(Real.pi:ℂ)*I) =
          (t:ℂ)*s.y ((t:ℂ)^2) x*s.y ((t:ℂ)^2) y /
            ((Real.pi:ℂ)*wall s b (t:ℂ)*wall s b (-(t:ℂ))) := by
  obtain ⟨n, hn⟩ := hV.column 0 (fun _ => 1) (fun _ => 0)
    (fun _ => analyticAt_const) (fun _ => analyticAt_const)
  obtain ⟨s, hs⟩ := hV.column 0 (fun _ => 0) (fun _ => 1)
    (fun _ => analyticAt_const) (fun _ => analyticAt_const)
  exact ⟨n, s, hn, hs, fun _ ht => kernel_jump hb hn hs ht⟩

end ABCFormal.PaperGreen
