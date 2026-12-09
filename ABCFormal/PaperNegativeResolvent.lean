import ABCFormal.PaperPhysicalResolvent

/-! At a negative real energy the physical-sheet Green kernel of a
nonnegative bounded potential is also a bounded inverse. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Complex MeasureTheory Set Twilight OperatorResolvent
open scoped ENNReal

private theorem left_bound {V : ℝ → ℝ} (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    (pos : ∀ᵐ x ∂halfLineMeasure, 0 ≤ V x) {z : ℂ} (hz : z.re < 0) :
    ShiftBound (realization hv) z (-z.re) := by
  intro u
  let A := realization hv
  let S := nonrealShiftHamiltonian A z
  have hR := PaperGreen.hamiltonian_nonnegative V hv pos u
  have hI : (@inner ℂ HalfLineSpace _ u (S u)).re =
      (@inner ℂ HalfLineSpace _ u (A.op u)).re - z.re * ‖(u:HalfLineSpace)‖^2 := by
    rw [show S u=A.op u-z • (u:HalfLineSpace) from nonrealShiftHamiltonian_apply A z u,
      inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re]
    have e0 : (@inner ℂ HalfLineSpace _ u u).im=0 := inner_self_im (𝕜:=ℂ) (u : HalfLineSpace)
    have eq : (@inner ℂ HalfLineSpace _ u u).re = ‖(u : HalfLineSpace)‖^2 :=
      (norm_sq_eq_re_inner (𝕜:=ℂ) (u:HalfLineSpace)).symm
    rw [e0,eq,mul_zero,sub_zero]
  have hle := (Complex.re_le_norm (@inner ℂ HalfLineSpace _ u (S u))).trans
    (norm_inner_le_norm (𝕜:=ℂ) (u:HalfLineSpace) (S u))
  rw [hI] at hle
  change 0 ≤ (@inner ℂ HalfLineSpace _ u (A.op u)).re at hR
  have c : -z.re*‖(u:HalfLineSpace)‖ ≤ ‖S u‖ := by
    by_cases hu : ‖(u:HalfLineSpace)‖=0
    · simp [hu]
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu))
    nlinarith
  change ‖(u:HalfLineSpace)‖ ≤ (1/(-z.re))*‖S u‖
  rw [one_div,mul_comm, ← div_eq_mul_inv]
  apply (le_div_iff₀ (neg_pos.mpr hz)).mpr
  simpa only [mul_comm] using c

private theorem neg_bijective {V : ℝ → ℝ} (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    (pos : ∀ᵐ x ∂halfLineMeasure, 0 ≤ V x) {z : ℂ} (hz : z.re < 0) :
    Function.Bijective (nonrealShiftHamiltonian (realization hv) z).toFun :=
  ⟨shift_injective _ (left_bound hv pos hz), shift_surjective _ (neg_pos.mpr hz)
    (left_bound hv pos hz) (left_bound hv pos (z:=star z) hz)⟩

private def domainInverse {V : ℝ → ℝ} (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    (pos : ∀ᵐ x ∂halfLineMeasure, 0 ≤ V x) {z : ℂ} (hz : z.re < 0) :=
  (LinearEquiv.ofBijective (nonrealShiftHamiltonian (realization hv) z).toFun (neg_bijective hv pos hz)).symm

def leftResolvent {V : ℝ → ℝ} (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    (pos : ∀ᵐ x ∂halfLineMeasure, 0 ≤ V x) {z : ℂ} (hz : z.re < 0) :
    HalfLineSpace →L[ℂ] HalfLineSpace :=
  ((realization hv).op.domain.subtype.comp (domainInverse hv pos hz).toLinearMap).mkContinuous (1/(-z.re))
    (fun f => by
      have h := left_bound hv pos hz (domainInverse hv pos hz f)
      have eq := (LinearEquiv.ofBijective (nonrealShiftHamiltonian (realization hv) z).toFun
        (neg_bijective hv pos hz)).apply_symm_apply f
      change nonrealShiftHamiltonian (realization hv) z (domainInverse hv pos hz f) = f at eq
      rw [eq] at h
      exact h)

/-- At a negative energy the bounded inverse of H−z of a nonnegative bounded
potential is characterized by the operator graph. -/
theorem negative_inverse {V : ℝ → ℝ} (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    (pos : ∀ᵐ x ∂halfLineMeasure, 0 ≤ V x) {z : ℂ} (hz : z.re < 0) :
    ∃ R : HalfLineSpace →L[ℂ] HalfLineSpace,
      ∀ f u : HalfLineSpace, (u,z • u+f) ∈ (PaperGreen.hamiltonian V hv).graph ↔ u=R f := by
  refine ⟨leftResolvent hv pos hz,fun f u => ⟨fun hg => ?_,?_⟩⟩
  · obtain ⟨w,hw,ew⟩ := (PaperGreen.hamiltonian V hv).mem_graph_iff.mp hg
    dsimp only at hw ew
    have eq : nonrealShiftHamiltonian (realization hv) z w = f := by
      rw [shift_apply_domain (realization hv) z w]
      change PaperGreen.hamiltonian V hv w - z • (w:HalfLineSpace) = f
      rw [hw,ew,add_sub_cancel_left]
    have h := (LinearEquiv.ofBijective (nonrealShiftHamiltonian (realization hv) z).toFun
      (neg_bijective hv pos hz)).symm_apply_apply w
    change domainInverse hv pos hz (nonrealShiftHamiltonian (realization hv) z w) = w at h
    rw [eq] at h
    rw [← hw, ← h]
    rfl
  · rintro rfl
    let w := domainInverse hv pos hz f
    have eq := (LinearEquiv.ofBijective (nonrealShiftHamiltonian (realization hv) z).toFun
      (neg_bijective hv pos hz)).apply_symm_apply f
    change nonrealShiftHamiltonian (realization hv) z w = f at eq
    rw [shift_apply_domain (realization hv) z w] at eq
    change (↑w,z • (w:HalfLineSpace)+f) ∈ (realization hv).op.graph
    rw [add_comm,← sub_eq_iff_eq_add.mp eq]
    exact (realization hv).op.mem_graph w

theorem negative_resolvent_kernel {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure) (pos : ∀ᵐ x ∂halfLineMeasure, 0 ≤ V x)
    {b : ℝ} (hb : 0 < b) (ext : ∀ x, b < x → V x=0) {p : ℂ} (hp : 0 < p.im) (hz : (p^2).re < 0)
    {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    let F := (hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) hc).toLp f
    (leftResolvent hv pos hz F : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun x => ∫ y in Ioi (0:ℝ), kernel (continuous_primitive loc) b p x y*f y := by
  obtain ⟨u,HG,repr⟩ := measurable_kernel_graph loc hv ext hp (jost_upper_ne_zero loc hv pos hb ext hp) hf hc
  obtain ⟨w,hw,ew⟩ := (PaperGreen.hamiltonian V hv).mem_graph_iff.mp HG
  let F := (hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) hc).toLp f
  have eq : nonrealShiftHamiltonian (realization hv) (p^2) w = F := by
    rw [shift_apply_domain (realization hv) (p^2) w]
    change PaperGreen.hamiltonian V hv w - p^2 • (w:HalfLineSpace) = F
    rw [hw,ew,add_sub_cancel_left]
  have h := (LinearEquiv.ofBijective (nonrealShiftHamiltonian (realization hv) (p^2)).toFun
    (neg_bijective hv pos hz)).symm_apply_apply w
  change domainInverse hv pos hz (nonrealShiftHamiltonian (realization hv) (p^2) w) = w at h
  rw [eq] at h
  change (↑(domainInverse hv pos hz F) : HalfLineSpace) =ᵐ[halfLineMeasure] _
  rw [h,hw]
  exact repr

end ABCFormal.PaperMeasurableTransfer
