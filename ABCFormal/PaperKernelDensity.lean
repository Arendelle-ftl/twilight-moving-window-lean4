import Twilight.HalfLineRealization
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Extension of an integral-kernel representation of a bounded operator on
L²(0,∞) from continuous compactly supported sources to every source. Each
row of the kernel must be square integrable; no uniform bound is needed. -/
noncomputable section
namespace ABCFormal.KernelDensity
open MeasureTheory Filter Set Twilight
open scoped Topology ENNReal ComplexConjugate

/-- A continuous function on the half-line with an exponentially decreasing
norm beyond some point is square integrable. -/
theorem memLp_of_exponential_tail {f : ℝ → ℂ} (hf : Continuous f) {a : ℝ} (ha : 0 < a)
    {C : ℝ} (h : ∀ᶠ x in atTop, ‖f x‖ ≤ C * Real.exp (-(a * x))) :
    MemLp f 2 halfLineMeasure := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp h
  let T := max R 0
  have ht : 0 ≤ T := le_max_right ..
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  have hc := (hf.norm.pow 2).integrableOn_Icc (μ := volume) (a := 0) (b := T) |>.mono_set
    Ioc_subset_Icc_self
  have htail : IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2) (Ioi T) := by
    apply (((integrableOn_exp_mul_Ioi (by linarith : -(2 * a) < 0) T).const_mul (C ^ 2)).mono'
      (hf.norm.pow 2).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hh := hR x ((le_max_left R 0).trans (le_of_lt hx))
    rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ‖f x‖ ^ 2 ≤ (C * Real.exp (-(a * x))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ = C ^ 2 * Real.exp (-(2 * a) * x) := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have htotal := hc.union htail
  rwa [Ioc_union_Ioi_eq_Ioi ht] at htotal

/-- A row bounded by `C e^{-ν|x-y|}` is square integrable in `y`. -/
theorem memLp_of_exponential_row {f : ℝ → ℂ} (hf : Continuous f) {x C ν : ℝ} (hν : 0 < ν)
    (h : ∀ y, 0 ≤ y → ‖f y‖ ≤ C * Real.exp (-ν * |x - y|)) :
    MemLp f 2 halfLineMeasure := by
  apply memLp_of_exponential_tail hf hν (C := C * Real.exp (ν * x))
  filter_upwards [eventually_ge_atTop (max x 0)] with y hy
  have hx : x ≤ y := (le_max_left x 0).trans hy
  refine (h y ((le_max_right x 0).trans hy)).trans_eq ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hx), mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- If a bounded operator agrees almost everywhere with an integral kernel on
continuous compactly supported sources, and each row of the kernel is square
integrable, then the same kernel represents it on all of L². -/
theorem kernel_rep_of_dense (R : HalfLineSpace →L[ℂ] HalfLineSpace) (k : ℝ → ℝ → ℂ)
    (rows : ∀ x, 0 < x → MemLp (k x) 2 halfLineMeasure)
    (core : ∀ (f : ℝ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f),
      (R ((hf.memLp_of_hasCompactSupport (μ := halfLineMeasure) (p := 2) hc).toLp f) : ℝ → ℂ)
        =ᵐ[halfLineMeasure] fun x => ∫ y in Ioi (0:ℝ), k x y * f y)
    (g : HalfLineSpace) :
    (R g : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => ∫ y in Ioi (0:ℝ), k x y * g y := by
  -- an approximating sequence from the dense smooth Dirichlet core
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (dirichletCoreOperator_dense_domain g)
  have rep (n : ℕ) : ∃ f : ℝ → ℂ, Continuous f ∧ HasCompactSupport f ∧
      ((u n : HalfLineSpace) : ℝ → ℂ) =ᵐ[halfLineMeasure] f := by
    obtain ⟨f, cf, hf, _, ef, _⟩ := dirichletCoreOperator_spec ⟨u n, hu n⟩
    exact ⟨f, cf.continuous, hf, ef⟩
  choose f cf hcf ef using rep
  have hun (n : ℕ) : u n = ((cf n).memLp_of_hasCompactSupport (μ := halfLineMeasure) (p := 2)
      (hcf n)).toLp (f n) := Lp.ext ((ef n).trans (MemLp.coeFn_toLp _).symm)
  -- each row is an L² functional
  have row_inner (x : ℝ) (hx : 0 < x) : ∃ Λ : HalfLineSpace →L[ℂ] ℂ, ∀ w : HalfLineSpace,
      Λ w = ∫ y in Ioi (0:ℝ), k x y * w y := by
    have hc : MemLp (fun y => conj (k x y)) 2 halfLineMeasure :=
      (Complex.conjCLE.toContinuousLinearMap).comp_memLp' (rows x hx)
    refine ⟨innerSL ℂ (hc.toLp _), fun w => ?_⟩
    rw [innerSL_apply_apply, L2.inner_def]
    change _ = ∫ y, k x y * w y ∂halfLineMeasure
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, Complex.conj_conj, mul_comm]
  -- convergence of the operator side along a subsequence, almost everywhere
  have hR : Tendsto (fun n => R (u n)) atTop (𝓝 (R g)) := (R.continuous.tendsto g).comp hlim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hR).exists_seq_tendsto_ae
  have hcore : ∀ᵐ x ∂halfLineMeasure, ∀ n, (R (u n) : ℝ → ℂ) x =
      ∫ y in Ioi (0:ℝ), k x y * f n y := by
    rw [ae_all_iff]
    intro n
    rw [hun n]
    exact core (f n) (cf n) (hcf n)
  filter_upwards [hae, hcore, ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx hc hpos
  obtain ⟨Λ, hΛ⟩ := row_inner x hpos
  have hk : Tendsto (fun i => Λ (u (ns i))) atTop (𝓝 (Λ g)) :=
    (Λ.continuous.tendsto g).comp (hlim.comp hns.tendsto_atTop)
  have heq (i : ℕ) : (R (u (ns i)) : ℝ → ℂ) x = Λ (u (ns i)) := by
    rw [hc, hΛ]
    apply integral_congr_ae
    filter_upwards [ef (ns i)] with y hy
    rw [hy]
  rw [← hΛ g]
  exact tendsto_nhds_unique (hx.congr heq) hk

end ABCFormal.KernelDensity
