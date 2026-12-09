import Twilight.HilbertCore
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The square-barrier potential on the actual half-line Hilbert space

This module constructs the bounded potential as an operator on L²(R₊),
proves its pointwise interpretation, norm bound, self-adjointness and
positivity. It constructs the actual smooth Dirichlet core differential
operator, proves its Green identity and symmetry, and proves the bounded
self-adjoint perturbation theorem. Density, essential self-adjointness of
the free core, and the spectral formula for its realization are not proved here.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff

namespace Twilight

def halfLineMeasure : Measure ℝ := volume.restrict (Set.Ioi 0)

instance halfLineMeasure_finiteOnCompacts : IsFiniteMeasureOnCompacts halfLineMeasure := by
  unfold halfLineMeasure
  infer_instance

abbrev HalfLineSpace := Lp ℂ 2 halfLineMeasure

def barrierSet (ell : ℝ) : Set ℝ := Set.Icc 1 (1 + ell)

def barrierCut (ell : ℝ) (u : HalfLineSpace) : HalfLineSpace :=
  ((Lp.memLp u).indicator (show MeasurableSet (barrierSet ell) from measurableSet_Icc).nullMeasurableSet).toLp
    ((barrierSet ell).indicator u)

theorem barrierCut_ae (ell : ℝ) (u : HalfLineSpace) :
    (barrierCut ell u : ℝ → ℂ) =ᵐ[halfLineMeasure] (barrierSet ell).indicator u :=
  MemLp.coeFn_toLp _

theorem barrierCut_add (ell : ℝ) (u v : HalfLineSpace) :
    barrierCut ell (u + v) = barrierCut ell u + barrierCut ell v := by
  apply Lp.ext
  filter_upwards [barrierCut_ae ell (u + v), barrierCut_ae ell u,
    barrierCut_ae ell v, Lp.coeFn_add u v,
    Lp.coeFn_add (barrierCut ell u) (barrierCut ell v)] with x hsum hu hv huv hcut
  rw [hsum, hcut]
  change (barrierSet ell).indicator (↑↑(u + v)) x = barrierCut ell u x + barrierCut ell v x
  rw [hu, hv]
  by_cases hx : x ∈ barrierSet ell
  · simp only [Set.indicator_of_mem hx]
    exact huv
  · simp [Set.indicator_of_notMem hx]

theorem barrierCut_smul (ell : ℝ) (c : ℂ) (u : HalfLineSpace) :
    barrierCut ell (c • u) = c • barrierCut ell u := by
  apply Lp.ext
  filter_upwards [barrierCut_ae ell (c • u), barrierCut_ae ell u,
    Lp.coeFn_smul c u, Lp.coeFn_smul c (barrierCut ell u)] with x hsum hu hcu hcut
  rw [hsum, hcut]
  change (barrierSet ell).indicator (↑↑(c • u)) x = c • barrierCut ell u x
  rw [hu]
  by_cases hx : x ∈ barrierSet ell
  · simp only [Set.indicator_of_mem hx]
    exact hcu
  · simp [Set.indicator_of_notMem hx]

theorem barrierCut_norm_le (ell : ℝ) (u : HalfLineSpace) :
    ‖barrierCut ell u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [barrierCut_ae ell u] with x hx
  rw [hx]
  by_cases hx : x ∈ barrierSet ell
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Multiplication by the characteristic function of the barrier interval. -/
def barrierProjection (ell : ℝ) : HalfLineSpace →L[ℂ] HalfLineSpace :=
  ({ toFun := barrierCut ell
     map_add' := barrierCut_add ell
     map_smul' := fun c u => by simpa using barrierCut_smul ell c u } :
    HalfLineSpace →ₗ[ℂ] HalfLineSpace).mkContinuous 1
      (fun u => by simpa using barrierCut_norm_le ell u)

@[simp] theorem barrierProjection_apply (ell : ℝ) (u : HalfLineSpace) :
    barrierProjection ell u = barrierCut ell u := rfl

theorem barrierProjection_idempotent (ell : ℝ) (u : HalfLineSpace) :
    barrierProjection ell (barrierProjection ell u) = barrierProjection ell u := by
  apply Lp.ext
  filter_upwards [barrierCut_ae ell (barrierCut ell u), barrierCut_ae ell u] with x h₂ h₁
  change barrierCut ell (barrierCut ell u) x = barrierCut ell u x
  rw [h₂]
  by_cases hx : x ∈ barrierSet ell
  · simp [Set.indicator_of_mem hx]
  · rw [h₁]
    simp [Set.indicator_of_notMem hx]

theorem barrierProjection_symmetric (ell : ℝ) (u v : HalfLineSpace) :
    @inner ℂ HalfLineSpace _ (barrierProjection ell u) v =
      @inner ℂ HalfLineSpace _ u (barrierProjection ell v) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [barrierCut_ae ell u, barrierCut_ae ell v] with x hu hv
  change @inner ℂ ℂ _ (barrierCut ell u x) (v x) =
    @inner ℂ ℂ _ (u x) (barrierCut ell v x)
  rw [hu, hv]
  by_cases hx : x ∈ barrierSet ell
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

theorem barrierProjection_selfAdjoint (ell : ℝ) :
    IsSelfAdjoint (barrierProjection ell) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  exact barrierProjection_symmetric ell

/-- The actual bounded multiplication operator V=q² 1_[1,1+ell]. -/
def halfLinePotential (q ell : ℝ) : HalfLineSpace →L[ℂ] HalfLineSpace :=
  (q ^ 2 : ℝ) • barrierProjection ell

theorem halfLinePotential_selfAdjoint (q ell : ℝ) :
    IsSelfAdjoint (halfLinePotential q ell) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change @inner ℂ HalfLineSpace _ ((q ^ 2 : ℝ) • barrierProjection ell x) y =
    @inner ℂ HalfLineSpace _ x ((q ^ 2 : ℝ) • barrierProjection ell y)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_real_left, inner_smul_real_right, barrierProjection_symmetric]

theorem barrierProjection_inner_self (ell : ℝ) (u : HalfLineSpace) :
    @inner ℂ HalfLineSpace _ u (barrierProjection ell u) =
      (‖barrierProjection ell u‖ ^ 2 : ℝ) := by
  have h := barrierProjection_symmetric ell u (barrierProjection ell u)
  rw [barrierProjection_idempotent] at h
  rw [← h]
  simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using!
    (@inner_self_eq_norm_sq_to_K ℂ HalfLineSpace _ _ _ (barrierProjection ell u))

/-- Bounded self-adjoint perturbations preserve the domain and self-adjointness
of a densely defined unbounded operator. The proof compares the actual adjoint
domains, so it does not assume a spectral decomposition or a resolvent formula. -/
theorem selfAdjoint_bounded_perturbation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →ₗ.[ℂ] E) (B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (B.toLinearMap +ᵥ A) := by
  let T : E →ₗ.[ℂ] E := B.toLinearMap +ᵥ A
  have hAdense : Dense (A.domain : Set E) := hA.dense_domain
  have hTdense : Dense (T.domain : Set E) := hAdense
  have hAeq : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hformalA : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint hAdense
    rwa [hAeq] at h
  have hBsym : ∀ x y : E, @inner ℂ E _ (B x) y = @inner ℂ E _ x (B y) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
  have hformalT : T.IsFormalAdjoint T := by
    intro x y
    change @inner ℂ E _ (B x + A x) y = @inner ℂ E _ x (B y + A y)
    rw [inner_add_left, inner_add_right, hBsym, hformalA]
  have hle : T ≤ T.adjoint := hformalT.le_adjoint hTdense
  have hdom : T.adjoint.domain ≤ T.domain := by
    intro y hy
    have hyA : y ∈ A.adjoint.domain := by
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨T.adjoint ⟨y, hy⟩ - B y, ?_⟩
      intro x
      rw [inner_sub_left, LinearPMap.adjoint_isFormalAdjoint hTdense, hBsym]
      change @inner ℂ E _ y (B x + A x) - @inner ℂ E _ y (B x) =
        @inner ℂ E _ y (A x)
      rw [inner_add_right, add_sub_cancel_left]
    rwa [hAeq] at hyA
  apply LinearPMap.isSelfAdjoint_def.mpr
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

/-- The graph relation of the free Dirichlet differential operator on smooth,
compactly supported functions vanishing at the endpoint. Representatives are
used only in this definition; the single-valuedness theorem below proves that
the resulting operator is well defined on L² equivalence classes. -/
def dirichletCoreRelation (u v : HalfLineSpace) : Prop :=
  ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f 0 = 0 ∧
    (u : ℝ → ℂ) =ᵐ[halfLineMeasure] f ∧
    (v : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => -deriv (deriv f) x

private theorem smooth_secondDeriv_add {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    deriv (deriv (f + g)) = deriv (deriv f) + deriv (deriv g) := by
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hg' := (contDiff_infty_iff_deriv.mp hg).2
  have h₁ : deriv (f + g) = deriv f + deriv g := by
    funext x
    exact deriv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  rw [h₁]
  funext x
  exact deriv_add (hf'.differentiable (by simp) x) (hg'.differentiable (by simp) x)

private theorem secondDeriv_const_smul (c : ℂ) (f : ℝ → ℂ) :
    deriv (deriv (c • f)) = c • deriv (deriv f) := by
  have h₁ : deriv (c • f) = c • deriv f := by
    funext x
    exact deriv_const_smul_field c f
  rw [h₁]
  funext x
  exact deriv_const_smul_field c (deriv f)

theorem dirichletCoreRelation_zero : dirichletCoreRelation 0 0 := by
  refine ⟨0, contDiff_const, ?_, rfl, ?_, ?_⟩
  · exact HasCompactSupport.zero
  · exact Lp.coeFn_zero _ _ _
  · filter_upwards [Lp.coeFn_zero ℂ 2 halfLineMeasure] with x hx
    simpa using hx

theorem dirichletCoreRelation_add {u₁ v₁ u₂ v₂ : HalfLineSpace}
    (h₁ : dirichletCoreRelation u₁ v₁) (h₂ : dirichletCoreRelation u₂ v₂) :
    dirichletCoreRelation (u₁ + u₂) (v₁ + v₂) := by
  rcases h₁ with ⟨f, hf, hfc, hf0, hu₁, hv₁⟩
  rcases h₂ with ⟨g, hg, hgc, hg0, hu₂, hv₂⟩
  refine ⟨f + g, hf.add hg, hfc.add hgc, by simp [hf0, hg0], ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add u₁ u₂, hu₁, hu₂] with x hsum h₁ h₂
    change (u₁ + u₂ : HalfLineSpace) x = f x + g x
    exact hsum.trans (congrArg₂ (· + ·) h₁ h₂)
  · filter_upwards [Lp.coeFn_add v₁ v₂, hv₁, hv₂] with x hsum h₁ h₂
    rw [smooth_secondDeriv_add hf hg]
    change (v₁ + v₂ : HalfLineSpace) x = -(deriv (deriv f) x + deriv (deriv g) x)
    rw [hsum]
    change v₁ x + v₂ x = _
    rw [h₁, h₂, neg_add]

theorem dirichletCoreRelation_smul (c : ℂ) {u v : HalfLineSpace}
    (h : dirichletCoreRelation u v) : dirichletCoreRelation (c • u) (c • v) := by
  rcases h with ⟨f, hf, hfc, hf0, hu, hv⟩
  refine ⟨c • f, hf.const_smul c, ?_, by simp [hf0], ?_, ?_⟩
  · exact hfc.smul_left
  · filter_upwards [Lp.coeFn_smul c u, hu] with x hsmul hux
    exact hsmul.trans (congrArg (c • ·) hux)
  · filter_upwards [Lp.coeFn_smul c v, hv] with x hsmul hvx
    rw [secondDeriv_const_smul]
    change (c • v : HalfLineSpace) x = -(c • deriv (deriv f) x)
    rw [hsmul]
    change c • v x = _
    rw [hvx, smul_neg]

/-- Taking two derivatives respects the half-line L² equivalence relation
for continuous representatives. No derivative is assigned to an arbitrary
measurable representative. -/
theorem halfLine_secondDeriv_ae_eq {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f =ᵐ[halfLineMeasure] g) :
    deriv (deriv f) =ᵐ[halfLineMeasure] deriv (deriv g) := by
  have heq : Set.EqOn f g (Set.Ioi 0) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hfg isOpen_Ioi hf.continuousOn hg.continuousOn
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun x hx => by
    have hnear : f =ᶠ[𝓝 x] g :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hx) fun y hy => heq hy
    exact hnear.deriv.deriv_eq

theorem dirichletCoreRelation_unique {u v w : HalfLineSpace}
    (hv : dirichletCoreRelation u v) (hw : dirichletCoreRelation u w) : v = w := by
  rcases hv with ⟨f, hf, _, _, huf, hvf⟩
  rcases hw with ⟨g, hg, _, _, hug, hwg⟩
  have hd := halfLine_secondDeriv_ae_eq hf.continuous hg.continuous (huf.symm.trans hug)
  apply Lp.ext
  filter_upwards [hvf, hwg, hd] with x hvx hwx hdx
  rw [hvx, hwx, hdx]

/-- A concrete graph in L²(R₊) × L²(R₊) for the smooth Dirichlet core. -/
def dirichletCoreGraph : Submodule ℂ (HalfLineSpace × HalfLineSpace) where
  carrier := {p | dirichletCoreRelation p.1 p.2}
  zero_mem' := dirichletCoreRelation_zero
  add_mem' := fun h₁ h₂ => dirichletCoreRelation_add h₁ h₂
  smul_mem' := fun c _ h => dirichletCoreRelation_smul c h

theorem dirichletCoreGraph_singleValued (p : HalfLineSpace × HalfLineSpace)
    (hp : p ∈ dirichletCoreGraph) (hp0 : p.1 = 0) : p.2 = 0 := by
  have hp' : dirichletCoreRelation 0 p.2 := by simpa [dirichletCoreGraph, hp0] using hp
  exact dirichletCoreRelation_unique hp' dirichletCoreRelation_zero

/-- The actual free differential operator -u'' on the smooth Dirichlet core.
Neither density nor self-adjointness of its closure is claimed here. -/
def dirichletCoreOperator : HalfLineSpace →ₗ.[ℂ] HalfLineSpace :=
  dirichletCoreGraph.toLinearPMap

theorem dirichletCoreOperator_graph : dirichletCoreOperator.graph = dirichletCoreGraph :=
  Submodule.toLinearPMap_graph_eq _ dirichletCoreGraph_singleValued

theorem dirichletCoreOperator_spec (u : dirichletCoreOperator.domain) :
    dirichletCoreRelation u (dirichletCoreOperator u) := by
  have h := dirichletCoreOperator.mem_graph u
  rwa [dirichletCoreOperator_graph] at h

/-- Every smooth compactly supported function with zero endpoint value gives
an actual element of the core domain, and the operator value is -f'' in L². -/
theorem smoothDirichlet_mem_domain (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hf0 : f 0 = 0) :
    ∃ u : dirichletCoreOperator.domain,
      ((u : HalfLineSpace) : ℝ → ℂ) =ᵐ[halfLineMeasure] f ∧
      (dirichletCoreOperator u : ℝ → ℂ) =ᵐ[halfLineMeasure]
        fun x => -deriv (deriv f) x := by
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hf'' := (contDiff_infty_iff_deriv.mp hf').2
  have hmem : MemLp f 2 halfLineMeasure := hf.continuous.memLp_of_hasCompactSupport hfc
  have hmem' : MemLp (fun x => -deriv (deriv f) x) 2 halfLineMeasure :=
    hf''.continuous.neg.memLp_of_hasCompactSupport hfc.deriv.deriv.neg
  let u : HalfLineSpace := hmem.toLp f
  let v : HalfLineSpace := hmem'.toLp (fun x => -deriv (deriv f) x)
  have hu : (u : ℝ → ℂ) =ᵐ[halfLineMeasure] f := MemLp.coeFn_toLp _
  have hv : (v : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => -deriv (deriv f) x :=
    MemLp.coeFn_toLp _
  have hgraph : (u, v) ∈ dirichletCoreOperator.graph := by
    rw [dirichletCoreOperator_graph]
    exact ⟨f, hf, hfc, hf0, hu, hv⟩
  obtain ⟨w, hw, hAw⟩ := (dirichletCoreOperator.mem_graph_iff).mp hgraph
  refine ⟨w, ?_, ?_⟩
  · simpa only [hw] using hu
  · simpa only [hAw] using hv

/-- The actual square-barrier Schrödinger differential operator on the smooth
Dirichlet core, with the same domain as the free core operator. -/
def halfLineCoreHamiltonian (q ell : ℝ) : HalfLineSpace →ₗ.[ℂ] HalfLineSpace :=
  (halfLinePotential q ell).toLinearMap +ᵥ dirichletCoreOperator

@[simp] theorem halfLineCoreHamiltonian_domain (q ell : ℝ) :
    (halfLineCoreHamiltonian q ell).domain = dirichletCoreOperator.domain := rfl

/-- Green's identity on the half-line for smooth compactly supported Dirichlet
representatives. Both boundary terms are proved to vanish. -/
theorem halfLine_green_identity {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (∫ x in Set.Ioi (0 : ℝ), star (f x) * deriv (deriv g) x) =
      ∫ x in Set.Ioi (0 : ℝ), star (deriv (deriv f) x) * g x := by
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hg' := (contDiff_infty_iff_deriv.mp hg).2
  have hf'' := (contDiff_infty_iff_deriv.mp hf').2
  have hg'' := (contDiff_infty_iff_deriv.mp hg').2
  have hdf (x : ℝ) : HasDerivAt (fun y => star (f y)) (star (deriv f x)) x := by
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      ((hf.differentiable (by simp) x).hasDerivAt)
  have hdf' (x : ℝ) : HasDerivAt (fun y => star (deriv f y))
      (star (deriv (deriv f) x)) x := by
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      ((hf'.differentiable (by simp) x).hasDerivAt)
  have hc₁ : Continuous (fun x => star (f x) * deriv g x) :=
    hf.continuous.star.mul hg'.continuous
  have hc₂ : Continuous (fun x => star (deriv f x) * g x) :=
    hf'.continuous.star.mul hg.continuous
  have hs₁ : HasCompactSupport (fun x => star (f x) * deriv g x) := hgc.deriv.mul_left
  have hs₂ : HasCompactSupport (fun x => star (deriv f x) * g x) := hgc.mul_left
  have hi₁ : IntegrableOn (fun x => star (f x) * deriv (deriv g) x) (Set.Ioi 0) :=
    (hf.continuous.star.mul hg''.continuous).integrable_of_hasCompactSupport
      hgc.deriv.deriv.mul_left |>.integrableOn
  have hi₂ : IntegrableOn (fun x => star (deriv f x) * deriv g x) (Set.Ioi 0) :=
    (hf'.continuous.star.mul hg'.continuous).integrable_of_hasCompactSupport
      hgc.deriv.mul_left |>.integrableOn
  have hi₃ : IntegrableOn (fun x => star (deriv (deriv f) x) * g x) (Set.Ioi 0) :=
    (hf''.continuous.star.mul hg.continuous).integrable_of_hasCompactSupport
      hgc.mul_left |>.integrableOn
  have hz₁ : Tendsto (fun x => star (f x) * deriv g x) (𝓝[>] 0) (𝓝 0) := by
    simpa [hf0] using (hc₁.continuousAt (x := 0)).tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hz₂ : Tendsto (fun x => star (deriv f x) * g x) (𝓝[>] 0) (𝓝 0) := by
    simpa [hg0] using (hc₂.continuousAt (x := 0)).tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have ht₁ : Tendsto (fun x => star (f x) * deriv g x) atTop (𝓝 0) :=
    hs₁.is_zero_at_infty.mono_left atTop_le_cocompact
  have ht₂ : Tendsto (fun x => star (deriv f x) * g x) atTop (𝓝 0) :=
    hs₂.is_zero_at_infty.mono_left atTop_le_cocompact
  have h₁ := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun x => star (f x)) (u' := fun x => star (deriv f x))
    (v := deriv g) (v' := deriv (deriv g))
    (fun x _ => hdf x) (fun x _ => (hg'.differentiable (by simp) x).hasDerivAt)
    hi₁ hi₂ hz₁ ht₁
  have h₂ := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun x => star (deriv f x)) (u' := fun x => star (deriv (deriv f) x))
    (v := g) (v' := deriv g)
    (fun x _ => hdf' x) (fun x _ => (hg.differentiable (by simp) x).hasDerivAt)
    hi₂ hi₃ hz₂ ht₂
  simpa only [sub_self, zero_sub, neg_neg] using h₁.trans (congrArg (fun z : ℂ => 0 - 0 - z) h₂)

/-- Symmetry of the concrete free Dirichlet core operator, derived from
integration by parts and the vanishing endpoint values of its representatives. -/
theorem dirichletCoreOperator_symmetric :
    dirichletCoreOperator.IsFormalAdjoint dirichletCoreOperator := by
  intro u v
  obtain ⟨f, hf, _, hf0, huf, hAf⟩ := dirichletCoreOperator_spec u
  obtain ⟨g, hg, hgc, hg0, hvg, hAg⟩ := dirichletCoreOperator_spec v
  have hl : @inner ℂ HalfLineSpace _ (dirichletCoreOperator u) v =
      -(∫ x, star (deriv (deriv f) x) * g x ∂halfLineMeasure) := by
    rw [L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hAf, hvg] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply', map_neg, neg_mul]
    rfl
  have hr : @inner ℂ HalfLineSpace _ u (dirichletCoreOperator v) =
      -(∫ x, star (f x) * deriv (deriv g) x ∂halfLineMeasure) := by
    rw [L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [huf, hAg] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply', mul_neg]
    rfl
  rw [hl, hr]
  exact congrArg Neg.neg (halfLine_green_identity hf hg hgc hf0 hg0).symm

/-- Symmetry of the actual square-barrier differential operator on its concrete
smooth Dirichlet core. This is not a claim that the core itself is self-adjoint. -/
theorem halfLineCoreHamiltonian_symmetric (q ell : ℝ) :
    (halfLineCoreHamiltonian q ell).IsFormalAdjoint (halfLineCoreHamiltonian q ell) := by
  have hV : ∀ x y : HalfLineSpace,
      @inner ℂ HalfLineSpace _ (halfLinePotential q ell x) y =
        @inner ℂ HalfLineSpace _ x (halfLinePotential q ell y) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (halfLinePotential_selfAdjoint q ell)
  intro x y
  change @inner ℂ HalfLineSpace _
      (halfLinePotential q ell x + dirichletCoreOperator x) y =
    @inner ℂ HalfLineSpace _ x
      (halfLinePotential q ell y + dirichletCoreOperator y)
  rw [inner_add_left, inner_add_right, hV]
  exact congrArg (_ + ·) (dirichletCoreOperator_symmetric x y)

end Twilight
