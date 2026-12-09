import ABCFormal.PaperKernelDensity
import ABCFormal.PaperSignedResolvent
import ABCFormal.PaperMeasurableKernelBound

/-! The physical-sheet Green kernel represents the bounded inverse of H−p²
on every L² source, for a compactly supported bounded real potential of
either sign, whenever the Jost function does not vanish. This includes
purely imaginary momenta. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Complex MeasureTheory Set Twilight
open scoped ENNReal

/-- Each row of the ordered kernel is continuous in the source variable. -/
theorem kernel_row_continuous {Q : ℝ → ℝ} (cQ : Continuous Q) (b : ℝ) (p : ℂ) (x : ℝ) :
    Continuous (fun y => kernel cQ b p x y) := by
  have cs : Continuous (column cQ (p^2) (0,1)).y :=
    continuous_iff_continuousAt.mpr fun t => ((column cQ (p^2) (0,1)).dy t).continuousAt
  have co : Continuous (jost cQ p b).y :=
    continuous_iff_continuousAt.mpr fun t => ((jost cQ p b).dy t).continuousAt
  exact ((cs.comp (continuous_const.min continuous_id)).mul
    (co.comp (continuous_const.max continuous_id))).div_const _

/-- Lemma 1.1(ii) for arbitrary L² data: if the Jost function does not vanish
at a point of the open upper half-plane, the bounded inverse exists and acts
on every source by the ordered Green kernel. -/
theorem measurable_resolvent_kernel_L2 {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure) {b : ℝ} (hb : 0 < b)
    (ext : ∀ x, b < x → V x = 0) {p : ℂ} (hp : 0 < p.im)
    (hF : (jost (continuous_primitive loc) p b).y 0 ≠ 0) :
    ∃ R : HalfLineSpace →L[ℂ] HalfLineSpace,
      (∀ f u : HalfLineSpace, (u,p^2 • u+f) ∈ (PaperGreen.hamiltonian V hv).graph ↔ u=R f) ∧
      ∀ g : HalfLineSpace, (R g : ℝ → ℂ) =ᵐ[halfLineMeasure]
        fun x => ∫ y in Ioi (0:ℝ), kernel (continuous_primitive loc) b p x y*g y := by
  obtain ⟨R,hR⟩ := (physical_inverse_iff loc hv hb ext hp).mpr hF
  obtain ⟨C,-,hC⟩ := kernel_exponential_bound loc ext hp hF
  refine ⟨R,hR,KernelDensity.kernel_rep_of_dense R _ (fun x hx => ?_) (fun f hf hc => ?_)⟩
  · exact KernelDensity.memLp_of_exponential_row (kernel_row_continuous _ b p x) hp
      (fun y hy => hC x y hx.le hy)
  · obtain ⟨u,HG,repr⟩ := measurable_kernel_graph loc hv ext hp hF hf hc
    rw [← (hR _ u).mp HG]
    exact repr

end ABCFormal.PaperMeasurableTransfer
