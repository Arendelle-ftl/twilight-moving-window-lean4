import ABCFormal.PaperMeasurableResolvent
import ABCFormal.OperatorResolvent

/-! Identification of the physical-sheet kernel with the bounded inverse
of the actual Dirichlet Hamiltonian for compactly supported real potentials. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Complex MeasureTheory Set Filter Twilight MovingGreen
open scoped Topology Interval ENNReal

def realization {V : ℝ → ℝ} (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure) :
    OperatorResolvent.Realization HalfLineSpace where
  op := PaperGreen.hamiltonian V hv
  selfAdjoint := PaperGreen.hamiltonian_selfAdjoint V hv
  closed := by
    rw [PaperGreen.hamiltonian_eq_closure]
    apply LinearPMap.IsClosable.closure_isClosed
    apply boundedPerturbation_closable
    have hh := halfLineCoreHamiltonian_closable 0 0
    simpa [halfLineCoreHamiltonian,halfLinePotential] using hh

/-- At a nonreal energy the bounded inverse of H−z exists and is characterized
by the operator graph, for every real bounded potential. -/
theorem nonreal_inverse {V : ℝ → ℝ} (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∃ R : HalfLineSpace →L[ℂ] HalfLineSpace,
      ∀ f u : HalfLineSpace, (u,z • u+f) ∈ (PaperGreen.hamiltonian V hv).graph ↔ u=R f := by
  let A := realization hv
  refine ⟨OperatorResolvent.halfLineResolvent A z hz,fun f u => ⟨fun hg => ?_,?_⟩⟩
  · obtain ⟨v,hv',H⟩ := (PaperGreen.hamiltonian V hv).mem_graph_iff.mp hg
    have eq : A.op v - z • (v:HalfLineSpace)=f := by
      change PaperGreen.hamiltonian V hv v - z • (v:HalfLineSpace)=f
      rw [hv',H,add_sub_cancel_left]
    exact hv'.symm.trans (OperatorResolvent.halfLineResolvent_unique A _ hz f v eq).symm
  · rintro rfl
    let v := OperatorResolvent.halfLineResolventDomain A z hz f
    refine (PaperGreen.hamiltonian V hv).mem_graph_iff.mpr ⟨v,rfl,?_⟩
    exact (sub_eq_iff_eq_add.mp (OperatorResolvent.halfLineResolvent_equation A _ hz f)).trans (add_comm ..)

/-- A zero on the open upper momentum sheet produces a nonzero eigenvector
of the actual closed operator. -/
theorem upper_zero_eigenvector {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure) {b : ℝ} (hb : 0 < b)
    (ext : ∀ x, b < x → V x=0) {p : ℂ} (hp : 0 < p.im)
    (zero : (jost (continuous_primitive loc) p b).y 0 = 0) :
    ∃ u : (PaperGreen.hamiltonian V hv).domain, (u : HalfLineSpace) ≠ 0 ∧
      PaperGreen.hamiltonian V hv u = p^2 • (u : HalfLineSpace) := by
  let o := jost (continuous_primitive loc) p b
  have co : Continuous o.y := continuous_iff_continuousAt.mpr fun x => (o.dy x).continuousAt
  have hm : MemLp o.y 2 halfLineMeasure := by
    apply continuous_memLp_two_of_exp_norm_tail co hb.le hp (C:=1)
    intro x hx
    rw [show o.y x = _ from jost_exterior loc ext p hx,norm_exp,mul_one]
    congr 1
    simp [Complex.mul_re]
  let U := hm.toLp o.y
  have U0 : U ≠ 0 := by
    intro hu
    have ae : o.y =ᵐ[halfLineMeasure] (0 : ℝ → ℂ) := by
      have he : (U : ℝ → ℂ) =ᵐ[halfLineMeasure] o.y := hm.coeFn_toLp
      rw [hu] at he
      exact he.symm.trans (Lp.coeFn_zero ℂ 2 halfLineMeasure)
    have h := Measure.eqOn_open_of_ae_eq (μ:=volume) (U:=Ioi (0:ℝ)) ae isOpen_Ioi co.continuousOn continuous_zero.continuousOn hb
    have hb1 : o.y b=1 := (jost_data (continuous_primitive loc) p b).1
    exact one_ne_zero (hb1.symm.trans h)
  have hQ (x : ℝ) : (primitive V x:ℂ) = ∫ t in (0:ℝ)..x, (V t:ℂ) := intervalIntegral.integral_ofReal.symm
  have HG := PaperGreen.quasi_forced_graph hv loc (continuous_primitive loc) hQ
    (f:=(0:ℝ → ℂ)) continuous_zero hm MemLp.zero zero o.dy (fun x => by simpa using o.dr x)
  rw [MemLp.toLp_zero,add_zero] at HG
  obtain ⟨u,hu,h⟩ := (PaperGreen.hamiltonian V hv).mem_graph_iff.mp HG
  exact ⟨u, hu ▸ U0, by simpa only [hu] using h⟩

theorem jost_nonreal_ne_zero {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure) {b : ℝ} (hb : 0 < b)
    (ext : ∀ x, b < x → V x=0) {p : ℂ} (hp : 0 < p.im) (hz : (p^2).im ≠ 0) :
    (jost (continuous_primitive loc) p b).y 0 ≠ 0 := by
  intro h
  obtain ⟨u,hu,e⟩ := upper_zero_eigenvector loc hv hb ext hp h
  have hh := OperatorResolvent.nonrealShiftHamiltonian_inverse_bound (realization hv) hz u
  rw [OperatorResolvent.shift_apply_domain (realization hv) (p^2) u,show (realization hv).op u = _ from e,
    sub_self,norm_zero,mul_zero] at hh
  exact hu (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

/-- A nonnegative potential also excludes negative-energy bound states. -/
theorem jost_upper_ne_zero {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure) (pos : ∀ᵐ x ∂halfLineMeasure, 0 ≤ V x)
    {b : ℝ} (hb : 0 < b) (ext : ∀ x, b < x → V x=0) {p : ℂ} (hp : 0 < p.im) :
    (jost (continuous_primitive loc) p b).y 0 ≠ 0 := by
  by_cases hz : (p^2).im ≠ 0
  · exact jost_nonreal_ne_zero loc hv hb ext hp hz
  push Not at hz
  intro zero
  obtain ⟨u,hu,e⟩ := upper_zero_eigenvector loc hv hb ext hp zero
  have H := PaperGreen.hamiltonian_nonnegative V hv pos u
  have hnormEq : (@inner ℂ HalfLineSpace _ u u).re = ‖(u : HalfLineSpace)‖^2 :=
    (norm_sq_eq_re_inner (𝕜:=ℂ) (u : HalfLineSpace)).symm
  rw [e,inner_smul_right,Complex.mul_re,hz,zero_mul,sub_zero,hnormEq] at H
  have hnorm := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hRe : p.re=0 := by rw [pow_two,Complex.mul_im] at hz; nlinarith
  rw [pow_two,Complex.mul_re,hRe,zero_mul,zero_sub] at H
  exact (not_lt_of_ge H) (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hp hp)) hnorm)

/-- On compact continuous data the bounded inverse of H−p² is exactly the
ordered Green integral, with no spectral-normalization or nonvanishing input. -/
theorem measurable_resolvent_kernel {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure) {b : ℝ} (hb : 0 < b)
    (ext : ∀ x, b < x → V x=0) {p : ℂ} (hp : 0 < p.im) (hz : (p^2).im ≠ 0)
    {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    let F := (hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) hc).toLp f
    (OperatorResolvent.halfLineResolvent (realization hv) (p^2) hz F : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun x => ∫ y in Ioi (0:ℝ), kernel (continuous_primitive loc) b p x y*f y := by
  obtain ⟨u,HG,repr⟩ := measurable_kernel_graph loc hv ext hp (jost_nonreal_ne_zero loc hv hb ext hp hz) hf hc
  obtain ⟨w,hw,ew⟩ := (PaperGreen.hamiltonian V hv).mem_graph_iff.mp HG
  have he := OperatorResolvent.halfLineResolvent_unique (realization hv) (p^2) hz _ w (by
    change PaperGreen.hamiltonian V hv w - p^2 • (w : HalfLineSpace) = _
    rw [hw,ew,add_sub_cancel_left])
  dsimp only
  rw [he,hw]
  exact repr

/-- The analytic formula and the actual closed-operator kernel use the
same normalization, including at potential and source interfaces. -/
theorem kernel_eq_ordered {Q : ℝ → ℝ} (cQ : Continuous Q) (b : ℝ) (p : ℂ) (x y : ℝ) :
    let n := column cQ (p^2) (1,0)
    let s := column cQ (p^2) (0,1)
    kernel cQ b p x y = PaperGreenAlgebra.ordered n.y s.y (n.slope b) (s.slope b) b p x y := by
  dsimp only [kernel]
  rw [(jost_data cQ p b).2.2]
  rfl

/-- The real-axis jump of the very same two-parameter kernel that represents
both branches of the Hilbert-space resolvent. -/
theorem physical_kernel_jump {V : ℝ → ℝ} (loc : LocallyIntegrable V volume) (b : ℝ)
    {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    let cQ := continuous_primitive loc
    let s := column cQ ((t:ℂ)^2) (0,1)
    let F := PaperGreenAlgebra.F (s.y b) (s.slope b)
    (kernel cQ b (t:ℂ) x y - kernel cQ b (-(t:ℂ)) x y)/(2*(Real.pi:ℂ)*I) =
      (t:ℂ)*s.y x*s.y y/((Real.pi:ℂ)*F t*F (-(t:ℂ))) := by
  dsimp only
  simp only [kernel_eq_ordered]
  rw [neg_sq]
  have H := measurable_jump loc b ht x y
  dsimp only at H
  rwa [Complex.ofReal_pow] at H

end ABCFormal.PaperMeasurableTransfer
