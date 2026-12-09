import ABCFormal.SobolevDomain
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Weak derivatives on the half-line

`ABCFormal.SobolevDomain` describes `H²(0,∞)` by absolutely continuous
representatives, as in Teschl, *Mathematical Methods in Quantum Mechanics*, §2.7.
This module proves that the description agrees with the definition by weak
derivatives, following Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations*, §8.2: a primitive has its integrand as weak derivative
(Lemma 8.2), a function with zero weak derivative is constant (Lemma 8.1), and an
`L²` function with weak derivative in `L²` is the primitive of that derivative up
to a constant (Theorem 8.2). The domain theorem then holds with either definition.
-/

noncomputable section
namespace ABCFormal.SobolevDomain
open MeasureTheory Set Filter Twilight Metric Function
open scoped Topology ContDiff Interval ENNReal

/-- `g` is a weak derivative of `u` on `(0,∞)`: `∫ u φ' = -∫ g φ` for every real smooth
function `φ` with compact support in the open half-line. -/
def HasWeakDeriv (u g : ℝ → ℂ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    ∫ x, deriv φ x • u x ∂halfLineMeasure = -∫ x, φ x • g x ∂halfLineMeasure

/-- The Sobolev space `H²(0,∞)` defined by weak derivatives: `u`, `u'`, `u''` in `L²`. -/
def H2weak : Set HalfLineSpace :=
  {u | ∃ v w : HalfLineSpace, HasWeakDeriv u v ∧ HasWeakDeriv v w}

/-- The boundary value of a class: the value at `0` of a representative continuous on
`[0,∞)`. Such representatives agree on `[0,∞)` (`continuous_rep_eqOn`). -/
def HasBoundaryValue (u : HalfLineSpace) (c : ℂ) : Prop :=
  ∃ f : ℝ → ℂ, ContinuousOn f (Ici 0) ∧ (u : ℝ → ℂ) =ᵐ[halfLineMeasure] f ∧ f 0 = c

private theorem ofReal_test {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (fun x => (φ x : ℂ)) ∧ HasCompactSupport (fun x => (φ x : ℂ)) ∧
      deriv (fun x => (φ x : ℂ)) = fun x => ((deriv φ x : ℝ) : ℂ) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hφ, hc.comp_left Complex.ofReal_zero, ?_⟩
  funext x
  exact ((hφ.differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv

private theorem integrable_smul_of_memLp {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) {u : ℝ → ℂ} (hu : MemLp u 2 halfLineMeasure) :
    Integrable (fun x => ψ x • u x) halfLineMeasure := by
  have h1 : MemLp (fun x => (ψ x : ℂ)) 2 halfLineMeasure :=
    (Complex.continuous_ofReal.comp hψ).memLp_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero)
  refine (L2.integrable_inner (𝕜 := ℂ) (h1.toLp _) (hu.toLp u)).congr ?_
  filter_upwards [h1.coeFn_toLp, hu.coeFn_toLp] with x e1 e2
  rw [e1, e2, RCLike.inner_apply', Complex.conj_ofReal, Complex.real_smul]

/-- **Brezis, Lemma 8.2.** A function absolutely continuous on `[0,∞)` with locally
integrable derivative `g` has `g` as weak derivative. -/
theorem IsPrimitive.hasWeakDeriv {f g : ℝ → ℂ} (h : IsPrimitive f g)
    (hg : ∀ R, IntegrableOn g (Ioc 0 R)) : HasWeakDeriv f g := by
  intro φ hφ hc hs
  obtain ⟨cφ, ccφ, dφ⟩ := ofReal_test hφ hc
  have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl (0:ℝ) (hs h)
  have hd1 : ContDiff ℝ 1 (fun x => (φ x : ℂ)) := cφ.of_le (by simp)
  have hdc : Continuous fun x => ((deriv φ x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hφ.continuous_deriv (by simp))
  have hdcs : HasCompactSupport fun x => ((deriv φ x : ℝ) : ℂ) :=
    hc.deriv.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  have e1 : ∫ x, deriv φ x • f x ∂halfLineMeasure =
      ∫ x in Ioi (0:ℝ), (((deriv φ x : ℝ) : ℂ) * f 0 +
        ((deriv φ x : ℝ) : ℂ) * ∫ t in (0:ℝ)..x, g t) := by
    show ∫ x in Ioi (0:ℝ), deriv φ x • f x = _
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [h x (le_of_lt hx), Complex.real_smul, mul_add]
  have ia : IntegrableOn (fun x => ((deriv φ x : ℝ) : ℂ) * f 0) (Ioi 0) :=
    ((hdc.mul continuous_const).integrable_of_hasCompactSupport hdcs.mul_right).integrableOn
  have ib : IntegrableOn (fun x => ((deriv φ x : ℝ) : ℂ) * ∫ t in (0:ℝ)..x, g t) (Ioi 0) :=
    integrableOn_mul_of_compact hdc hdcs (continuousOn_primitive_Ici hg)
  have p1 := integral_Ioi_deriv hd1 ccφ
  have p2 := integral_deriv_mul_primitive hg hd1 ccφ
  rw [dφ] at p1 p2
  rw [e1, integral_add ia ib, integral_mul_const, p1, p2, hφ0, Complex.ofReal_zero, neg_zero,
    zero_mul, zero_add]
  congr 1

/-- **Brezis, Lemma 8.1.** A function locally integrable on `(0,∞)` whose weak derivative
vanishes is almost everywhere constant. -/
theorem eq_const_of_hasWeakDeriv_zero {u : ℝ → ℂ}
    (hloc : LocallyIntegrableOn u (Ioi 0) halfLineMeasure)
    (hint : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Integrable (fun x => ψ x • u x) halfLineMeasure)
    (h : HasWeakDeriv u 0) : ∃ c : ℂ, ∀ᵐ x ∂halfLineMeasure, u x = c := by
  let b : ContDiffBump (1:ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let ψ₀ : ℝ → ℝ := b.normed volume
  have hψ₀ : ContDiff ℝ ∞ ψ₀ := b.contDiff_normed
  have hψ₀c : HasCompactSupport ψ₀ := b.hasCompactSupport_normed
  have hψ₀s : tsupport ψ₀ ⊆ Ioi 0 := by
    rw [b.tsupport_normed_eq]
    intro x hx
    rw [mem_closedBall, Real.dist_eq, abs_le] at hx
    have hr : b.rOut = 1/2 := rfl
    rw [hr] at hx
    simp only [mem_Ioi]
    linarith [hx.1]
  have hψ₀1 : ∫ x, ψ₀ x = 1 := b.integral_normed
  let c : ℂ := ∫ x, ψ₀ x • u x ∂halfLineMeasure
  refine ⟨c, ?_⟩
  have key : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
      ∫ x, ψ x • (u x - c) ∂halfLineMeasure = 0 := by
    intro ψ hψ hψc hψs
    let I : ℝ := ∫ x, ψ x
    let χ : ℝ → ℝ := fun x => ψ x - I * ψ₀ x
    have hχ : ContDiff ℝ ∞ χ := hψ.sub (contDiff_const.mul hψ₀)
    have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
    have hψ₀i : Integrable ψ₀ := hψ₀.continuous.integrable_of_hasCompactSupport hψ₀c
    have hχint : ∫ x, χ x = 0 := by
      show ∫ x, (ψ x - I * ψ₀ x) = 0
      rw [integral_sub hψi (hψ₀i.const_mul I), integral_const_mul, hψ₀1, mul_one, sub_self]
    -- the support of `χ` lies in a compact subset of `(0,∞)`
    have hK : IsCompact (tsupport ψ ∪ tsupport ψ₀) := hψc.isCompact.union hψ₀c.isCompact
    obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open isOpen_Ioi
      (union_subset hψs hψ₀s)
    have hlow (x : ℝ) (hx : x ≤ δ) : χ x = 0 := by
      have hxK : x ∉ tsupport ψ ∪ tsupport ψ₀ := fun hm => by
        have h1 := hδK (closedBall_subset_cthickening hm δ
          (show x - δ ∈ closedBall x δ by
            rw [mem_closedBall, Real.dist_eq]; simp [abs_of_pos hδ]))
        simp only [mem_Ioi] at h1
        linarith
      simp only [χ, image_eq_zero_of_notMem_tsupport (fun h => hxK (Or.inl h)),
        image_eq_zero_of_notMem_tsupport (fun h => hxK (Or.inr h)), mul_zero, sub_zero]
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    have hhigh (x : ℝ) (hx : |r| + 1 ≤ x) : χ x = 0 := by
      have hxK : x ∉ tsupport ψ ∪ tsupport ψ₀ := fun hm => by
        have h1 := mem_closedBall_zero_iff.mp (hr hm)
        rw [Real.norm_eq_abs] at h1
        linarith [le_abs_self x, le_abs_self r]
      simp only [χ, image_eq_zero_of_notMem_tsupport (fun h => hxK (Or.inl h)),
        image_eq_zero_of_notMem_tsupport (fun h => hxK (Or.inr h)), mul_zero, sub_zero]
    -- the primitive of `χ` is a test function with derivative `χ`
    let φ : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, χ t
    have hφd (x : ℝ) : HasDerivAt φ (χ x) x :=
      intervalIntegral.integral_hasDerivAt_right (hχ.continuous.intervalIntegrable _ _)
        hχ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
        hχ.continuous.continuousAt
    have hφdd : deriv φ = χ := funext fun x => (hφd x).deriv
    have hφ : ContDiff ℝ ∞ φ :=
      contDiff_infty_iff_deriv.mpr ⟨fun x => (hφd x).differentiableAt, hφdd ▸ hχ⟩
    have hφlow (x : ℝ) (hx : x ≤ δ) : φ x = 0 := by
      show ∫ t in (0:ℝ)..x, χ t = 0
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun t ht => hlow t ?_]
      · simp
      · rcases le_total 0 x with h0 | h0
        · rw [uIcc_of_le h0] at ht; exact ht.2.trans hx
        · rw [uIcc_of_ge h0] at ht; exact ht.2.trans hδ.le
    have hφhigh (x : ℝ) (hx : |r| + 1 ≤ x) : φ x = 0 := by
      have hx0 : 0 ≤ x := le_trans (by positivity) hx
      show ∫ t in (0:ℝ)..x, χ t = 0
      rw [intervalIntegral.integral_of_le hx0, setIntegral_eq_integral_of_forall_compl_eq_zero, hχint]
      intro t ht
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht | ht
      · exact hlow t (ht.trans hδ.le)
      · exact hhigh t (hx.trans ht.le)
    have hsupp : support φ ⊆ Icc δ (|r| + 1) := by
      intro x hx
      by_contra hm
      simp only [mem_Icc, not_and_or, not_le] at hm
      rcases hm with hm | hm
      · exact hx (hφlow x hm.le)
      · exact hx (hφhigh x hm.le)
    have hφc : HasCompactSupport φ :=
      HasCompactSupport.intro isCompact_Icc fun x hx => by
        by_contra hne
        exact hx (hsupp hne)
    have hφs : tsupport φ ⊆ Ioi 0 := fun x hx =>
      lt_of_lt_of_le hδ (closure_minimal hsupp isClosed_Icc hx).1
    have h0 := h φ hφ hφc hφs
    rw [hφdd] at h0
    simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero] at h0
    -- expand `∫ χ u` and compare with `∫ ψ (u - c)`
    have iu := hint ψ hψ.continuous hψc
    have iu₀ := hint ψ₀ hψ₀.continuous hψ₀c
    have e1 : ∫ x, χ x • u x ∂halfLineMeasure =
        ∫ x, ψ x • u x ∂halfLineMeasure - (I : ℂ) * c := by
      have e : (fun x => χ x • u x) = fun x => ψ x • u x - (I : ℂ) * (ψ₀ x • u x) := by
        funext x
        simp only [χ, Complex.real_smul]
        push_cast
        ring
      rw [e, integral_sub iu (iu₀.const_mul _), integral_const_mul]
    have hIψ : ∫ x, ψ x ∂halfLineMeasure = I := by
      show ∫ x in Ioi (0:ℝ), ψ x = ∫ x, ψ x
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hψs h)
    have e2 : ∫ x, ψ x • (u x - c) ∂halfLineMeasure =
        ∫ x, ψ x • u x ∂halfLineMeasure - (I : ℂ) * c := by
      have ic : Integrable (fun x => ψ x • c) halfLineMeasure :=
        (hψi.integrableOn (s := Ioi 0)).smul_const c
      simp only [smul_sub]
      rw [integral_sub iu ic, integral_smul_const, hIψ, Complex.real_smul]
    rw [e2, ← e1, h0]
  have hl : LocallyIntegrableOn (fun x => u x - c) (Ioi 0) halfLineMeasure :=
    hloc.sub (continuousOn_const.locallyIntegrableOn measurableSet_Ioi)
  have hz := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl key
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with x hx hp
  exact sub_eq_zero.mp (hx hp)

/-- **Brezis, Theorem 8.2.** If `u, g ∈ L²(0,∞)` and `g` is a weak derivative of `u`, then
`u` has the representative `c + ∫₀ˣ g`, which is continuous on `[0,∞)`. -/
theorem hasWeakDeriv_rep {u g : ℝ → ℂ} (hu : MemLp u 2 halfLineMeasure)
    (hg : MemLp g 2 halfLineMeasure) (h : HasWeakDeriv u g) :
    ∃ c : ℂ, u =ᵐ[halfLineMeasure] fun x => c + ∫ t in (0:ℝ)..x, g t := by
  have ig := integrableOn_Ioc_of_memLp hg
  have hp : IsPrimitive (fun x => ∫ t in (0:ℝ)..x, g t) g := fun x _ => by simp
  have hU := hp.hasWeakDeriv ig
  have cU : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, g t) (Ici 0) := continuousOn_primitive_Ici ig
  have hint (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
      Integrable (fun x => ψ x • (u x - ∫ t in (0:ℝ)..x, g t)) halfLineMeasure := by
    have i1 := integrable_smul_of_memLp hψ hψc hu
    have i2 : Integrable (fun x => ψ x • ∫ t in (0:ℝ)..x, g t) halfLineMeasure := by
      have h2 := integrableOn_mul_of_compact (Complex.continuous_ofReal.comp hψ)
        (hψc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero) cU
      refine h2.congr (Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, Complex.real_smul]
    simp only [smul_sub]
    exact i1.sub i2
  have hloc : LocallyIntegrableOn (fun x => u x - ∫ t in (0:ℝ)..x, g t) (Ioi 0)
      halfLineMeasure :=
    ((hu.locallyIntegrable (by norm_num)).locallyIntegrableOn _).sub
      ((cU.mono Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi)
  have h0 : HasWeakDeriv (fun x => u x - ∫ t in (0:ℝ)..x, g t) 0 := by
    intro φ hφ hc hs
    have e := h φ hφ hc hs
    have eU := hU φ hφ hc hs
    have i1 := integrable_smul_of_memLp (hφ.continuous_deriv (by simp)) hc.deriv hu
    have i2 : Integrable (fun x => deriv φ x • ∫ t in (0:ℝ)..x, g t) halfLineMeasure := by
      have h2 := integrableOn_mul_of_compact
        (Complex.continuous_ofReal.comp (hφ.continuous_deriv (by simp)))
        (hc.deriv.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero) cU
      refine h2.congr (Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, Complex.real_smul]
    simp only [smul_sub, Pi.zero_apply, smul_zero, integral_zero, neg_zero]
    rw [integral_sub i1 i2, e, eU, sub_self]
  obtain ⟨c, hc⟩ := eq_const_of_hasWeakDeriv_zero hloc hint h0
  exact ⟨c, hc.mono fun x hx => by linear_combination hx⟩

/-- The two descriptions of `H²(0,∞)` agree: weak derivatives in `L²` (Brezis, §8.2) and
absolutely continuous representatives (Teschl, (2.120)). -/
theorem h2weak_eq : H2weak = H2 := by
  ext u
  constructor
  · rintro ⟨v, w, hv, hw⟩
    obtain ⟨c, hc⟩ := hasWeakDeriv_rep (Lp.memLp u) (Lp.memLp v) hv
    obtain ⟨d, hd⟩ := hasWeakDeriv_rep (Lp.memLp v) (Lp.memLp w) hw
    refine ⟨fun x => c + ∫ t in (0:ℝ)..x, (d + ∫ s in (0:ℝ)..t, (w : ℝ → ℂ) s),
      fun x => d + ∫ t in (0:ℝ)..x, (w : ℝ → ℂ) t, (w : ℝ → ℂ),
      ⟨?_, fun x _ => by simp, fun x _ => by simp, (Lp.memLp v).ae_eq hd, Lp.memLp w⟩⟩
    filter_upwards [hc, ae_restrict_mem measurableSet_Ioi] with x hx hp
    rw [hx, primitive_congr hd (le_of_lt hp)]
  · rintro ⟨f, f', f'', h⟩
    have h1 := h.first.hasWeakDeriv (integrableOn_Ioc_of_memLp h.memLp')
    have h2 := h.second.hasWeakDeriv (integrableOn_Ioc_of_memLp h.memLp'')
    refine ⟨h.memLp'.toLp f', h.memLp''.toLp f'', fun φ hφ hc hs => ?_, fun φ hφ hc hs => ?_⟩
    · have e1 : ∫ x, deriv φ x • (u : ℝ → ℂ) x ∂halfLineMeasure =
          ∫ x, deriv φ x • f x ∂halfLineMeasure :=
        integral_congr_ae (h.ae.mono fun x hx => by simp only [hx])
      have e2 : ∫ x, φ x • (h.memLp'.toLp f' : ℝ → ℂ) x ∂halfLineMeasure =
          ∫ x, φ x • f' x ∂halfLineMeasure :=
        integral_congr_ae (h.memLp'.coeFn_toLp.mono fun x hx => by simp only [hx])
      rw [e1, e2]
      exact h1 φ hφ hc hs
    · have e1 : ∫ x, deriv φ x • (h.memLp'.toLp f' : ℝ → ℂ) x ∂halfLineMeasure =
          ∫ x, deriv φ x • f' x ∂halfLineMeasure :=
        integral_congr_ae (h.memLp'.coeFn_toLp.mono fun x hx => by simp only [hx])
      have e2 : ∫ x, φ x • (h.memLp''.toLp f'' : ℝ → ℂ) x ∂halfLineMeasure =
          ∫ x, φ x • f'' x ∂halfLineMeasure :=
        integral_congr_ae (h.memLp''.coeFn_toLp.mono fun x hx => by simp only [hx])
      rw [e1, e2]
      exact h2 φ hφ hc hs

/-- **The Dirichlet domain, weak form.** For a real bounded potential the domain of `H_V`
is `{u ∈ H²(0,∞) : u(0) = 0}` with `H²` defined by weak derivatives and `u(0)` the value
of the continuous representative. -/
theorem hamiltonian_domain_eq_weak (V : ℝ → ℝ)
    (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) :
    ((PaperGreen.hamiltonian V hV).domain : Set HalfLineSpace) =
      {u | u ∈ H2weak ∧ HasBoundaryValue u 0} := by
  rw [hamiltonian_domain_eq, h2weak_eq]
  ext u
  constructor
  · rintro ⟨f, f', f'', h, h0⟩
    exact ⟨⟨f, f', f'', h⟩, f, h.first.continuousOn (integrableOn_Ioc_of_memLp h.memLp'),
      h.ae, h0⟩
  · rintro ⟨⟨f, f', f'', h⟩, g, cg, hg, g0⟩
    refine ⟨f, f', f'', h, ?_⟩
    rw [continuous_rep_eqOn (h.first.continuousOn (integrableOn_Ioc_of_memLp h.memLp')) cg
      (h.ae.symm.trans hg) self_mem_Ici, g0]

end ABCFormal.SobolevDomain
