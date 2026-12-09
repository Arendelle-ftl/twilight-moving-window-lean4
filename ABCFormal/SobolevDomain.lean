import ABCFormal.PaperGreen
import Twilight.FreeHalfLineSelfAdjoint
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The Sobolev description of the Dirichlet domain

The Sobolev space `H²(0,∞)` is described as in Teschl, *Mathematical Methods in
Quantum Mechanics*, 2nd ed., §2.7: a class belongs to it when it has a
representative `f` such that `f` and `f'` are absolutely continuous on `[0,∞)`,
that is, integrals of their derivatives from the endpoint, and `f, f', f''` are
square integrable. The boundary value `u(0)` is the value at `0` of this
continuous representative; it does not depend on the representative.

The main theorem identifies the graph closure of the smooth Dirichlet core with
`{u ∈ H²(0,∞) : u(0) = 0}`, with `H₀u = -u''`, and gives the same domain for
every bounded real potential. Integration by parts against a primitive is
proved by Fubini's theorem on a triangle.
-/

noncomputable section
namespace ABCFormal.SobolevDomain
open MeasureTheory Set Filter Twilight
open scoped Topology ContDiff ComplexConjugate Interval ENNReal

/-- Square-integrable functions on the half-line are integrable on every `(0,R]`. -/
theorem integrableOn_Ioc_of_memLp {g : ℝ → ℂ} (hg : MemLp g 2 halfLineMeasure) (R : ℝ) :
    IntegrableOn g (Ioc 0 R) := by
  have e : halfLineMeasure.restrict (Ioc 0 R) = volume.restrict (Ioc 0 R) := by
    rw [halfLineMeasure, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
  have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) R)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have h := hg.restrict (Ioc 0 R)
  rw [e] at h
  exact h.integrable one_le_two

/-- A compactly supported function vanishes, with its derivative, beyond some point. -/
theorem exists_right_vanishing {Φ : ℝ → ℂ} (hc : HasCompactSupport Φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ x → Φ x = 0 ∧ deriv Φ x = 0 := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨|r| + 1, by positivity, fun x hx => ?_⟩
  have hx' : x ∉ tsupport Φ := fun h => by
    have h' := mem_closedBall_zero_iff.mp (hr h)
    rw [Real.norm_eq_abs] at h'
    linarith [le_abs_self x, le_abs_self r]
  exact ⟨image_eq_zero_of_notMem_tsupport hx',
    Function.notMem_support.mp fun h => hx' (support_deriv_subset h)⟩

/-- The primitive from the endpoint is continuous on the closed half-line. -/
theorem continuousOn_primitive_Ici {G : ℝ → ℂ} (hG : ∀ R, IntegrableOn G (Ioc 0 R)) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..x, G t) (Ici 0) := by
  intro x hx
  have hx0 : (0:ℝ) ≤ x + 1 := by linarith [mem_Ici.mp hx]
  have hI : IntegrableOn G (uIcc 0 (x+1)) := by
    rw [uIcc_of_le hx0, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hG _
  have hmem : x ∈ uIcc (0:ℝ) (x+1) := by
    rw [uIcc_of_le hx0]; exact ⟨hx, by linarith⟩
  refine ((intervalIntegral.continuousOn_primitive_interval hI) x hmem).mono_of_mem_nhdsWithin ?_
  rw [uIcc_of_le hx0]
  exact mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one x)))
    fun y hy => ⟨hy.1, le_of_lt hy.2⟩

/-- A continuous compactly supported function times a function continuous on the
closed half-line is integrable on the half-line. -/
theorem integrableOn_mul_of_compact {Φ G : ℝ → ℂ} (hΦ : Continuous Φ) (hc : HasCompactSupport Φ)
    (hG : ContinuousOn G (Ici 0)) : IntegrableOn (fun x => Φ x * G x) (Ioi 0) := by
  obtain ⟨R, hR, hz⟩ := exists_right_vanishing hc
  have hI : IntegrableOn (fun x => Φ x * G x) (Icc 0 R) :=
    (hΦ.continuousOn.mul (hG.mono Icc_subset_Ici_self)).integrableOn_compact isCompact_Icc
  have hJ : IntegrableOn (fun x => Φ x * G x) (Ioi R) :=
    (integrableOn_zero).congr_fun (fun x hx => by simp [(hz x (le_of_lt hx)).1]) measurableSet_Ioi
  have h := (hI.mono_set Ioc_subset_Icc_self).union hJ
  rwa [Ioc_union_Ioi_eq_Ioi hR.le] at h

/-- Integration by parts against a primitive. Let `g` be integrable on each
`(0,R]` and let `Φ` be `C¹` with compact support in `ℝ`. Then
`∫₀^∞ Φ'(x) (∫₀^x g) dx = -∫₀^∞ Φ g`. Nothing is assumed about `Φ(0)`, since the
primitive vanishes at the endpoint. The proof is Fubini's theorem on the
triangle `0 < t ≤ x ≤ R` (Teschl, Problem 2.30). -/
theorem integral_deriv_mul_primitive {g : ℝ → ℂ} (hg : ∀ R, IntegrableOn g (Ioc 0 R))
    {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ 1 Φ) (hc : HasCompactSupport Φ) :
    ∫ x in Ioi (0:ℝ), deriv Φ x * ∫ t in (0:ℝ)..x, g t = -∫ t in Ioi (0:ℝ), Φ t * g t := by
  obtain ⟨R, hR, hz⟩ := exists_right_vanishing hc
  have hdc : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  have hder (x : ℝ) : HasDerivAt Φ (deriv Φ x) x := (hΦ.differentiable one_ne_zero x).hasDerivAt
  have hL : ∫ x in Ioi (0:ℝ), deriv Φ x * ∫ t in (0:ℝ)..x, g t =
      ∫ x in Ioc 0 R, deriv Φ x * ∫ t in (0:ℝ)..x, g t := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
    intro x hx
    have : R ≤ x := le_of_not_gt fun h => hx.2 ⟨hx.1, h.le⟩
    simp [(hz x this).2]
  have hRt : ∫ t in Ioi (0:ℝ), Φ t * g t = ∫ t in Ioc 0 R, Φ t * g t := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
    intro x hx
    have : R ≤ x := le_of_not_gt fun h => hx.2 ⟨hx.1, h.le⟩
    simp [(hz x this).1]
  rw [hL, hRt]
  let F : ℝ → ℝ → ℂ := fun x t => if t ≤ x then deriv Φ x * g t else 0
  have hgi : Integrable g (volume.restrict (Ioc (0:ℝ) R)) := hg R
  have hdi : Integrable (deriv Φ) (volume.restrict (Ioc (0:ℝ) R)) :=
    (hdc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0:ℝ) R)).prod (volume.restrict (Ioc (0:ℝ) R))) := by
    have hp := hdi.mul_prod hgi
    refine (hp.indicator (measurableSet_le measurable_snd measurable_fst)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, F, indicator, mem_ofPred_eq]
  have inner_t (x : ℝ) (hx : x ∈ Ioc 0 R) :
      ∫ t in Ioc 0 R, F x t = deriv Φ x * ∫ t in (0:ℝ)..x, g t := by
    have e : (fun t => F x t) = (Iic x).indicator (fun t => deriv Φ x * g t) := by
      funext t; simp only [F, indicator, mem_Iic]
    have hs : Ioc 0 R ∩ Iic x = Ioc 0 x := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hx.2⟩, h3⟩
    rw [e, setIntegral_indicator measurableSet_Iic, hs, intervalIntegral.integral_of_le hx.1.le,
      integral_const_mul]
  have inner_x (t : ℝ) (ht : t ∈ Ioc 0 R) :
      ∫ x in Ioc 0 R, F x t = -(Φ t * g t) := by
    have e : (fun x => F x t) = (Ici t).indicator (fun x => deriv Φ x * g t) := by
      funext x; simp only [F, indicator, mem_Ici]
    have hs : Ioc 0 R ∩ Ici t = Icc t R := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩; exact ⟨⟨ht.1.trans_le h3, h2⟩, h3⟩
    rw [e, setIntegral_indicator measurableSet_Ici, hs, integral_mul_const,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
        (hdc.intervalIntegrable _ _), (hz R le_rfl).1]
    ring
  calc ∫ x in Ioc 0 R, deriv Φ x * ∫ t in (0:ℝ)..x, g t
      = ∫ x in Ioc 0 R, ∫ t in Ioc 0 R, F x t :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx => (inner_t x hx).symm
    _ = ∫ t in Ioc 0 R, ∫ x in Ioc 0 R, F x t := integral_integral_swap hF
    _ = ∫ t in Ioc 0 R, -(Φ t * g t) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht => inner_x t ht
    _ = -∫ t in Ioc 0 R, Φ t * g t := integral_neg _

/-- The integral of the derivative of a compactly supported `C¹` function over the
half-line is minus its endpoint value. -/
theorem integral_Ioi_deriv {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ 1 Φ) (hc : HasCompactSupport Φ) :
    ∫ x in Ioi (0:ℝ), deriv Φ x = -Φ 0 := by
  obtain ⟨R, hR, hz⟩ := exists_right_vanishing hc
  have hdc : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun x hx => (hz x (le_of_not_gt fun h => hx.2 ⟨hx.1, h.le⟩)).2),
    ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hΦ.differentiable one_ne_zero x).hasDerivAt) (hdc.intervalIntegrable _ _),
    (hz R le_rfl).1, zero_sub]


/-- `f` is absolutely continuous on `[0,∞)` with derivative `g`: its value at each
`x ≥ 0` is its endpoint value plus the integral of `g` over `(0,x]`. -/
def IsPrimitive (f g : ℝ → ℂ) : Prop := ∀ x, 0 ≤ x → f x = f 0 + ∫ t in (0:ℝ)..x, g t

theorem IsPrimitive.continuousOn {f g : ℝ → ℂ} (h : IsPrimitive f g)
    (hg : ∀ R, IntegrableOn g (Ioc 0 R)) : ContinuousOn f (Ici 0) :=
  (continuousOn_const.add (continuousOn_primitive_Ici hg)).congr fun x hx => h x hx

/-- A `C¹` function is the primitive of its derivative. -/
theorem isPrimitive_of_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) : IsPrimitive f (deriv f) := by
  intro x _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hf.differentiable one_ne_zero t).hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)]
  ring

/-- Representatives of an element of `H²(0,∞)`: `f` and `f'` are absolutely continuous
on `[0,∞)` with derivatives `f'` and `f''`, and `f'` and `f''` are square integrable.
The function `f` is square integrable because it represents `u`. -/
structure H2Rep (u : HalfLineSpace) (f f' f'' : ℝ → ℂ) : Prop where
  ae : (u : ℝ → ℂ) =ᵐ[halfLineMeasure] f
  first : IsPrimitive f f'
  second : IsPrimitive f' f''
  memLp' : MemLp f' 2 halfLineMeasure
  memLp'' : MemLp f'' 2 halfLineMeasure

/-- The Sobolev space `H²(0,∞)` (Teschl, (2.120)). -/
def H2 : Set HalfLineSpace := {u | ∃ f f' f'', H2Rep u f f' f''}

/-- The subspace `{u ∈ H²(0,∞) : u(0) = 0}`. The boundary value is the value of the
continuous representative, which does not depend on the representative
(`H2Rep.boundary_unique`). -/
def H2Dirichlet : Set HalfLineSpace := {u | ∃ f f' f'', H2Rep u f f' f'' ∧ f 0 = 0}

/-- Two functions continuous on `[0,∞)` that agree almost everywhere on the half-line
agree on `[0,∞)`, the endpoint included. -/
theorem continuous_rep_eqOn {f g : ℝ → ℂ} (cf : ContinuousOn f (Ici 0))
    (cg : ContinuousOn g (Ici 0)) (h : f =ᵐ[halfLineMeasure] g) : EqOn f g (Ici 0) := by
  have hopen : EqOn f g (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq h isOpen_Ioi (cf.mono Ioi_subset_Ici_self)
      (cg.mono Ioi_subset_Ici_self)
  intro x hx
  rcases (mem_Ici.mp hx).lt_or_eq with h | h
  · exact hopen h
  · subst h
    have t1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      ((cf 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    have t2 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      ((cg 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    exact tendsto_nhds_unique t1
      (t2.congr' (eventually_nhdsWithin_of_forall fun y hy => (hopen hy).symm))

/-- Two continuous representatives of the same class agree on the closed half-line. -/
theorem H2Rep.eqOn {u : HalfLineSpace} {f f' f'' g g' g'' : ℝ → ℂ}
    (hf : H2Rep u f f' f'') (hg : H2Rep u g g' g'') : EqOn f g (Ici 0) :=
  continuous_rep_eqOn (hf.first.continuousOn (integrableOn_Ioc_of_memLp hf.memLp'))
    (hg.first.continuousOn (integrableOn_Ioc_of_memLp hg.memLp')) (hf.ae.symm.trans hg.ae)

/-- The boundary value of an element of `H²(0,∞)` is well defined. -/
theorem H2Rep.boundary_unique {u : HalfLineSpace} {f f' f'' g g' g'' : ℝ → ℂ}
    (hf : H2Rep u f f' f'') (hg : H2Rep u g g' g'') : f 0 = g 0 :=
  hf.eqOn hg self_mem_Ici

/-- Green's identity between an element of `H²(0,∞)` vanishing at the endpoint and a
smooth compactly supported function vanishing there. Two integrations by parts
against primitives; both boundary terms vanish. -/
theorem green_identity {u : HalfLineSpace} {f f' f'' : ℝ → ℂ} (h : H2Rep u f f' f'')
    (h0 : f 0 = 0) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hψ0 : ψ 0 = 0) :
    ∫ x in Ioi (0:ℝ), deriv (deriv ψ) x * f x = ∫ x in Ioi (0:ℝ), ψ x * f'' x := by
  have i' := integrableOn_Ioc_of_memLp h.memLp'
  have i'' := integrableOn_Ioc_of_memLp h.memLp''
  have hd : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hd1 : ContDiff ℝ 1 (deriv ψ) := hd.of_le (by simp)
  have s1 : ∫ x in Ioi (0:ℝ), deriv (deriv ψ) x * f x =
      -∫ x in Ioi (0:ℝ), deriv ψ x * f' x := by
    rw [← integral_deriv_mul_primitive i' hd1 hc.deriv]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [h.first x (le_of_lt hx), h0, zero_add]
  have hF : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, f'' t) (Ici 0) :=
    continuousOn_primitive_Ici i''
  have s2 : ∫ x in Ioi (0:ℝ), deriv ψ x * f' x = -∫ x in Ioi (0:ℝ), ψ x * f'' x := by
    have e : ∫ x in Ioi (0:ℝ), deriv ψ x * f' x =
        ∫ x in Ioi (0:ℝ), (deriv ψ x * f' 0 + deriv ψ x * ∫ t in (0:ℝ)..x, f'' t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      simp only [h.second x (le_of_lt hx), mul_add]
    have ia : IntegrableOn (fun x => deriv ψ x * f' 0) (Ioi 0) :=
      ((hd.continuous.mul continuous_const).integrable_of_hasCompactSupport
        hc.deriv.mul_right).integrableOn
    have ib : IntegrableOn (fun x => deriv ψ x * ∫ t in (0:ℝ)..x, f'' t) (Ioi 0) :=
      integrableOn_mul_of_compact hd.continuous hc.deriv hF
    rw [e, integral_add ia ib, integral_mul_const, integral_Ioi_deriv hψ1 hc, hψ0, neg_zero,
      zero_mul, zero_add, integral_deriv_mul_primitive i'' hψ1 hc]
  rw [s1, s2, neg_neg]


set_option maxHeartbeats 700000 in
/-- Every element of `H²(0,∞)` with zero boundary value lies in the domain of the
closed free operator, which acts on it as `-u''`. The proof pairs `u` with the core
by Green's identity and uses that the closure is self-adjoint, hence has no proper
symmetric extension (Teschl, Corollary 2.2). -/
theorem free_graph_of_rep {u : HalfLineSpace} {f f' f'' : ℝ → ℂ} (h : H2Rep u f f' f'')
    (h0 : f 0 = 0) :
    (u, h.memLp''.neg.toLp (fun x => -f'' x)) ∈ (closedHalfLineHamiltonian 0 0).graph := by
  set T := closedHalfLineHamiltonian 0 0
  set y : HalfLineSpace := h.memLp''.neg.toLp (fun x => -f'' x)
  have hy : (y : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => -f'' x := MemLp.coeFn_toLp _
  have core : ∀ p ∈ (dirichletCoreOperator.graph : Set (HalfLineSpace × HalfLineSpace)),
      @inner ℂ HalfLineSpace _ y p.1 = @inner ℂ HalfLineSpace _ u p.2 := by
    intro p hp
    rw [SetLike.mem_coe, dirichletCoreOperator_graph] at hp
    obtain ⟨φ, hφ, hc, hφ0, ha, hb⟩ := hp
    let ψ : ℝ → ℂ := fun x => star (φ x)
    have hψ : ContDiff ℝ ∞ ψ := Complex.conjCLE.toContinuousLinearMap.contDiff.comp hφ
    have hψc : HasCompactSupport ψ := hc.comp_left (g := star) (star_zero _)
    have hψ0 : ψ 0 = 0 := by simp [ψ, hφ0]
    have hψ'' : deriv (deriv ψ) = fun x => star (deriv (deriv φ) x) := by
      have e1 : deriv ψ = fun x => star (deriv φ x) := deriv.star'
      rw [e1]
      exact deriv.star'
    have G := green_identity h h0 hψ hψc hψ0
    rw [hψ''] at G
    have e1 : @inner ℂ HalfLineSpace _ p.1 y = -∫ x in Ioi (0:ℝ), ψ x * f'' x := by
      rw [L2.inner_def, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [ha, hy] with x hx hyx
      rw [hx, hyx, RCLike.inner_apply']
      simp only [ψ, mul_neg]
      rfl
    have e2 : @inner ℂ HalfLineSpace _ p.2 u = -∫ x in Ioi (0:ℝ), star (deriv (deriv φ) x) * f x := by
      rw [L2.inner_def, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [hb, h.ae] with x hx hux
      rw [hx, hux, RCLike.inner_apply']
      simp only [map_neg, neg_mul]
      rfl
    rw [← inner_conj_symm, e1, ← inner_conj_symm u, e2, G]
  have hclosed : IsClosed {p : HalfLineSpace × HalfLineSpace |
      @inner ℂ HalfLineSpace _ y p.1 = @inner ℂ HalfLineSpace _ u p.2} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  have hsub : (dirichletCoreOperator.graph : Set (HalfLineSpace × HalfLineSpace)) ⊆
      {p : HalfLineSpace × HalfLineSpace |
        @inner ℂ HalfLineSpace _ y p.1 = @inner ℂ HalfLineSpace _ u p.2} :=
    fun ⦃p⦄ hp => core p hp
  have hpair : ∀ x : T.domain, @inner ℂ HalfLineSpace _ y (x : HalfLineSpace) =
      @inner ℂ HalfLineSpace _ u (T x) := by
    intro x
    have hx : ((x : HalfLineSpace), T x) ∈ dirichletCoreOperator.graph.topologicalClosure := by
      rw [← closedFreeHalfLineHamiltonian_graph 0]
      exact T.mem_graph x
    change ((x : HalfLineSpace), T x) ∈
      closure (dirichletCoreOperator.graph : Set (HalfLineSpace × HalfLineSpace)) at hx
    exact (closure_minimal hsub hclosed) hx
  have hdom : u ∈ T.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists u ⟨y, hpair⟩
  have hval : T.adjoint ⟨u, hdom⟩ = y :=
    LinearPMap.adjoint_apply_eq (closedHalfLineHamiltonian_dense_domain 0 0) ⟨u, hdom⟩ hpair
  have hself : T.adjoint = T :=
    LinearPMap.isSelfAdjoint_def.mp (closedFreeHalfLineHamiltonian_selfAdjoint 0)
  have hg : (u, y) ∈ T.adjoint.graph := T.adjoint.mem_graph_iff.mpr ⟨⟨u, hdom⟩, rfl, hval⟩
  rwa [hself] at hg


theorem halfLineMeasure_ne_zero : halfLineMeasure ≠ 0 := by
  rw [halfLineMeasure, Ne, Measure.restrict_eq_zero, Real.volume_Ioi]
  exact ENNReal.top_ne_zero

theorem halfLineMeasure_Iic_ne_top (x : ℝ) : halfLineMeasure (Iic x) ≠ (⊤ : ℝ≥0∞) := by
  rw [halfLineMeasure, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
  exact measure_Ioc_lt_top.ne

/-- The indicator of `(0,x]` as a vector of the half-line Hilbert space. -/
def window (x : ℝ) : HalfLineSpace :=
  indicatorConstLp 2 measurableSet_Iic (halfLineMeasure_Iic_ne_top x) (1 : ℂ)

/-- The primitive at `x ≥ 0` is the pairing with the window `(0,x]`. -/
theorem primitive_eq_inner {x : ℝ} (hx : 0 ≤ x) (g : HalfLineSpace) :
    ∫ t in (0:ℝ)..x, (g : ℝ → ℂ) t = @inner ℂ HalfLineSpace _ (window x) g := by
  rw [window, L2.inner_indicatorConstLp_one, intervalIntegral.integral_of_le hx]
  have e : halfLineMeasure.restrict (Iic x) = volume.restrict (Ioc 0 x) := by
    rw [halfLineMeasure, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  rw [e]

/-- Convergence in `L²` gives pointwise convergence of primitives on `[0,∞)`. -/
theorem tendsto_primitive {g : ℕ → HalfLineSpace} {h : HalfLineSpace}
    (hg : Tendsto g atTop (𝓝 h)) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => ∫ t in (0:ℝ)..x, (g n : ℝ → ℂ) t) atTop
      (𝓝 (∫ t in (0:ℝ)..x, (h : ℝ → ℂ) t)) := by
  simp only [primitive_eq_inner hx]
  exact tendsto_const_nhds.inner hg

/-- Functions equal almost everywhere on the half-line have the same primitives there. -/
theorem primitive_congr {g h : ℝ → ℂ} (e : g =ᵐ[halfLineMeasure] h) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0:ℝ)..x, g t = ∫ t in (0:ℝ)..x, h t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp e] with t ht hmem
  rw [uIoc_of_le hx] at hmem
  exact ht hmem.1

/-- The interpolation inequality `‖f'‖² ≤ ‖f‖ ‖f''‖` on the smooth Dirichlet core,
from one integration by parts. -/
theorem core_interpolation {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h0 : f 0 = 0) {a b d : HalfLineSpace} (ha : (a : ℝ → ℂ) =ᵐ[halfLineMeasure] f)
    (hb : (b : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => -deriv (deriv f) x)
    (hd : (d : ℝ → ℂ) =ᵐ[halfLineMeasure] deriv f) : ‖d‖ ^ 2 ≤ ‖a‖ * ‖b‖ := by
  have e : @inner ℂ HalfLineSpace _ d d = @inner ℂ HalfLineSpace _ a b := by
    rw [L2.inner_def, L2.inner_def]
    calc ∫ x, @inner ℂ ℂ _ (d x) (d x) ∂halfLineMeasure
        = ∫ x, ((Complex.normSq (deriv f x) : ℝ) : ℂ) ∂halfLineMeasure := by
          apply integral_congr_ae
          filter_upwards [hd] with x hx
          rw [hx, RCLike.inner_apply', Complex.normSq_eq_conj_mul_self]
      _ = ((∫ x, Complex.normSq (deriv f x) ∂halfLineMeasure : ℝ) : ℂ) := integral_complex_ofReal
      _ = ∫ x, star (f x) * (-deriv (deriv f) x) ∂halfLineMeasure :=
          (halfLine_dirichlet_energy hf hc h0).symm
      _ = ∫ x, @inner ℂ ℂ _ (a x) (b x) ∂halfLineMeasure := by
          apply integral_congr_ae
          filter_upwards [ha, hb] with x hx hy
          rw [hx, hy, RCLike.inner_apply']
          rfl
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) d, e]
  exact re_inner_le_norm a b

private theorem deriv_sub_eq {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    deriv (fun x => f x - g x) = fun x => deriv f x - deriv g x := by
  funext x
  exact deriv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)

private theorem deriv_deriv_sub_eq {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    deriv (deriv (fun x => f x - g x)) = fun x => deriv (deriv f) x - deriv (deriv g) x := by
  rw [deriv_sub_eq hf hg]
  exact deriv_sub_eq (contDiff_infty_iff_deriv.mp hf).2 (contDiff_infty_iff_deriv.mp hg).2

private theorem hasCompactSupport_sub {f g : ℝ → ℂ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) : HasCompactSupport (fun x => f x - g x) := by
  change HasCompactSupport (f-g)
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Every graph limit of the smooth Dirichlet core lies in `H²(0,∞)`, vanishes at the
endpoint, and the limit of the core values is `-u''`. The first derivatives converge
in `L²` by the interpolation inequality; primitives converge pointwise, and
almost-everywhere convergent subsequences identify the limits. -/
theorem rep_of_free_closure {u y : HalfLineSpace}
    (h : (u, y) ∈ dirichletCoreOperator.graph.topologicalClosure) :
    ∃ f f' f'' : ℝ → ℂ, H2Rep u f f' f'' ∧ f 0 = 0 ∧
      (y : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => -f'' x := by
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp h
  have rep (n : ℕ) : dirichletCoreRelation (p n).1 (p n).2 := by
    have h := hp n
    rw [SetLike.mem_coe, dirichletCoreOperator_graph] at h
    exact h
  choose f hf hc h0 hu hy using rep
  have hU : Tendsto (fun n => (p n).1) atTop (𝓝 u) := (continuous_fst.tendsto _).comp hlim
  have hY : Tendsto (fun n => (p n).2) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hlim
  have hf1 (n : ℕ) : ContDiff ℝ ∞ (deriv (f n)) := (contDiff_infty_iff_deriv.mp (hf n)).2
  have hm (n : ℕ) : MemLp (deriv (f n)) 2 halfLineMeasure :=
    (hf1 n).continuous.memLp_of_hasCompactSupport (hc n).deriv
  let d : ℕ → HalfLineSpace := fun n => (hm n).toLp _
  have hd (n : ℕ) : (d n : ℝ → ℂ) =ᵐ[halfLineMeasure] deriv (f n) := (hm n).coeFn_toLp
  have hcauchy : CauchySeq d := by
    obtain ⟨b, hb0, hb, hbt⟩ := cauchySeq_iff_le_tendsto_0.mp hU.cauchySeq
    obtain ⟨M, _, hM⟩ := cauchySeq_bdd hY.cauchySeq
    refine cauchySeq_iff_le_tendsto_0.mpr
      ⟨fun N => Real.sqrt (b N * M), fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
    · intro n m N hn hm'
      have key : ‖d n - d m‖ ^ 2 ≤ ‖(p n).1 - (p m).1‖ * ‖(p n).2 - (p m).2‖ := by
        apply core_interpolation ((hf n).sub (hf m)) (hasCompactSupport_sub (hc n) (hc m))
          (by simp [h0 n, h0 m])
        · filter_upwards [Lp.coeFn_sub (p n).1 (p m).1, hu n, hu m] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        · filter_upwards [Lp.coeFn_sub (p n).2 (p m).2, hy n, hy m] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, deriv_deriv_sub_eq (hf n) (hf m)]
          ring
        · filter_upwards [Lp.coeFn_sub (d n) (d m), hd n, hd m] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, deriv_sub_eq (hf n) (hf m)]
      have hb' : ‖(p n).1 - (p m).1‖ ≤ b N := by
        simpa only [dist_eq_norm] using hb n m N hn hm'
      have hM' : ‖(p n).2 - (p m).2‖ ≤ M := by
        simpa only [dist_eq_norm] using (hM n m).le
      rw [dist_eq_norm]
      apply Real.le_sqrt_of_sq_le
      exact key.trans (mul_le_mul hb' hM' (norm_nonneg _) (hb0 N))
    · have h := (Real.continuous_sqrt.tendsto _).comp (hbt.mul_const M)
      simpa only [Function.comp_def, zero_mul, Real.sqrt_zero] using h
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  let w : HalfLineSpace := -y
  have hW : Tendsto (fun n => -(p n).2) atTop (𝓝 w) := hY.neg
  have hP (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun n => deriv (f n) x - deriv (f n) 0) atTop
      (𝓝 (∫ t in (0:ℝ)..x, (w : ℝ → ℂ) t)) := by
    have e (n : ℕ) : deriv (f n) x - deriv (f n) 0 =
        ∫ t in (0:ℝ)..x, ((-(p n).2 : HalfLineSpace) : ℝ → ℂ) t := by
      rw [isPrimitive_of_contDiff ((hf1 n).of_le (by simp)) x hx, add_sub_cancel_left]
      apply primitive_congr _ hx
      filter_upwards [Lp.coeFn_neg (p n).2, hy n] with t h1 h2
      rw [h1, Pi.neg_apply, h2, neg_neg]
    simp only [e]
    exact tendsto_primitive hW hx
  have hF (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun n => f n x) atTop (𝓝 (∫ t in (0:ℝ)..x, (v : ℝ → ℂ) t)) := by
    have e (n : ℕ) : f n x = ∫ t in (0:ℝ)..x, (d n : ℝ → ℂ) t := by
      rw [isPrimitive_of_contDiff ((hf n).of_le (by simp)) x hx, h0 n, zero_add]
      exact primitive_congr (hd n).symm hx
    simp only [e]
    exact tendsto_primitive hv hx
  have : (ae halfLineMeasure).NeBot := ae_neBot.mpr halfLineMeasure_ne_zero
  have hpos : ∀ᵐ x ∂halfLineMeasure, 0 < x := ae_restrict_mem measurableSet_Ioi
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂halfLineMeasure, ∀ n, (d n : ℝ → ℂ) x = deriv (f n) x := ae_all_iff.mpr hd
  obtain ⟨x₀, hx₀, hx₀', hx₀p⟩ := (hae.and (hall.and hpos)).exists
  let D : ℂ := (v : ℝ → ℂ) x₀ - ∫ t in (0:ℝ)..x₀, (w : ℝ → ℂ) t
  have hD : Tendsto (fun i => deriv (f (ns i)) 0) atTop (𝓝 D) := by
    have h1 : Tendsto (fun i => deriv (f (ns i)) x₀) atTop (𝓝 ((v : ℝ → ℂ) x₀)) := by
      simpa only [hx₀'] using hx₀
    have h2 := (hP x₀ hx₀p.le).comp hns.tendsto_atTop
    have h3 := h1.sub h2
    simpa only [Function.comp_def, sub_sub_cancel] using h3
  have hVrep : (v : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => D + ∫ t in (0:ℝ)..x, (w : ℝ → ℂ) t := by
    filter_upwards [hae, hall, hpos] with x hx hx' hxp
    have h1 : Tendsto (fun i => deriv (f (ns i)) x) atTop (𝓝 ((v : ℝ → ℂ) x)) := by
      simpa only [hx'] using hx
    have h2 := hD.add ((hP x hxp.le).comp hns.tendsto_atTop)
    simp only [Function.comp_def, add_sub_cancel] at h2
    exact tendsto_nhds_unique h1 h2
  obtain ⟨ms, hms, hae'⟩ := (tendstoInMeasure_of_tendsto_Lp hU).exists_seq_tendsto_ae
  have hall' : ∀ᵐ x ∂halfLineMeasure, ∀ n, ((p n).1 : ℝ → ℂ) x = f n x := ae_all_iff.mpr hu
  have hUrep : (u : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => ∫ t in (0:ℝ)..x, (v : ℝ → ℂ) t := by
    filter_upwards [hae', hall', hpos] with x hx hx' hxp
    have h1 : Tendsto (fun i => f (ms i) x) atTop (𝓝 ((u : ℝ → ℂ) x)) := by
      simpa only [hx'] using hx
    exact tendsto_nhds_unique h1 ((hF x hxp.le).comp hms.tendsto_atTop)
  let g' : ℝ → ℂ := fun x => D + ∫ t in (0:ℝ)..x, (w : ℝ → ℂ) t
  let g : ℝ → ℂ := fun x => ∫ t in (0:ℝ)..x, g' t
  have m' : MemLp g' 2 halfLineMeasure := (Lp.memLp v).ae_eq hVrep
  refine ⟨g, g', (w : ℝ → ℂ), ⟨?_, ?_, ?_, m', Lp.memLp w⟩, by simp [g], ?_⟩
  · filter_upwards [hUrep, hpos] with x hx hxp
    rw [hx]
    exact primitive_congr hVrep hxp.le
  · intro x _
    simp [g]
  · intro x _
    simp [g']
  · filter_upwards [Lp.coeFn_neg y] with x hx
    simp only [w, hx, Pi.neg_apply, neg_neg]


/-- **The Dirichlet domain.** The graph of the closed free Dirichlet operator is
`{(u, -u'') : u ∈ H²(0,∞), u(0) = 0}`. -/
theorem free_graph_iff (u y : HalfLineSpace) :
    (u, y) ∈ (closedHalfLineHamiltonian 0 0).graph ↔
      ∃ f f' f'' : ℝ → ℂ, H2Rep u f f' f'' ∧ f 0 = 0 ∧
        (y : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => -f'' x := by
  constructor
  · intro h
    rw [closedFreeHalfLineHamiltonian_graph 0] at h
    exact rep_of_free_closure h
  · rintro ⟨f, f', f'', h, h0, hy⟩
    have e : y = h.memLp''.neg.toLp (fun x => -f'' x) :=
      Lp.ext (hy.trans (MemLp.coeFn_toLp _).symm)
    rw [e]
    exact free_graph_of_rep h h0

/-- The domain of the closed free Dirichlet operator is `{u ∈ H²(0,∞) : u(0) = 0}`. -/
theorem free_domain_eq :
    ((closedHalfLineHamiltonian 0 0).domain : Set HalfLineSpace) = H2Dirichlet := by
  ext u
  constructor
  · intro hu
    obtain ⟨f, f', f'', h, h0, _⟩ :=
      (free_graph_iff u _).mp ((closedHalfLineHamiltonian 0 0).mem_graph ⟨u, hu⟩)
    exact ⟨f, f', f'', h, h0⟩
  · rintro ⟨f, f', f'', h, h0⟩
    obtain ⟨w, hw, _⟩ := (closedHalfLineHamiltonian 0 0).mem_graph_iff.mp (free_graph_of_rep h h0)
    have hw' : (w : HalfLineSpace) = u := hw
    rw [← hw']
    exact w.property

/-- **The Dirichlet domain with a potential.** For a real bounded potential the graph of
`H_V` is `{(u, -u'' + Vu) : u ∈ H²(0,∞), u(0) = 0}`. -/
theorem hamiltonian_graph_iff (V : ℝ → ℝ) (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure)
    (u y : HalfLineSpace) :
    (u, y) ∈ (PaperGreen.hamiltonian V hV).graph ↔
      ∃ f f' f'' : ℝ → ℂ, H2Rep u f f' f'' ∧ f 0 = 0 ∧
        (y : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => -f'' x + V x * f x := by
  let T := closedHalfLineHamiltonian 0 0
  let P := PaperGreen.potential V hV
  have shift : (u, y) ∈ (PaperGreen.hamiltonian V hV).graph ↔ (u, y - P u) ∈ T.graph := by
    constructor
    · intro h
      obtain ⟨x, hx, hy⟩ := (PaperGreen.hamiltonian V hV).mem_graph_iff.mp h
      refine T.mem_graph_iff.mpr ⟨x, hx, ?_⟩
      have hx' : (x : HalfLineSpace) = u := hx
      change P x + T x = y at hy
      change T x = y - P u
      rw [← hy, hx']
      abel
    · intro h
      obtain ⟨x, hx, hy⟩ := T.mem_graph_iff.mp h
      refine (PaperGreen.hamiltonian V hV).mem_graph_iff.mpr ⟨x, hx, ?_⟩
      have hx' : (x : HalfLineSpace) = u := hx
      change P x + T x = y
      change T x = y - P u at hy
      rw [hy, hx']
      abel
  rw [shift, free_graph_iff]
  constructor
  · rintro ⟨f, f', f'', h, h0, hy⟩
    refine ⟨f, f', f'', h, h0, ?_⟩
    filter_upwards [hy, Lp.coeFn_sub y (P u), PaperGreen.potential_ae V hV u, h.ae]
      with x h1 h2 h3 h4
    rw [h2, Pi.sub_apply, h3, h4] at h1
    rw [← h1]
    ring
  · rintro ⟨f, f', f'', h, h0, hy⟩
    refine ⟨f, f', f'', h, h0, ?_⟩
    filter_upwards [hy, Lp.coeFn_sub y (P u), PaperGreen.potential_ae V hV u, h.ae]
      with x h1 h2 h3 h4
    rw [h2, Pi.sub_apply, h3, h4, h1]
    ring

/-- The domain of `H_V` is `{u ∈ H²(0,∞) : u(0) = 0}` for every real bounded potential. -/
theorem hamiltonian_domain_eq (V : ℝ → ℝ) (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) :
    ((PaperGreen.hamiltonian V hV).domain : Set HalfLineSpace) = H2Dirichlet :=
  free_domain_eq

end ABCFormal.SobolevDomain
