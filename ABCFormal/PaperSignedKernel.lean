import ABCFormal.PaperMeasurableKernelBound
import ABCFormal.PaperSchurRow
import ABCFormal.PaperSchur

/-! Uniform bounds for compact-source Green solutions for signed potentials. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Set MeasureTheory Twilight
open scoped ENNReal

theorem kernel_compact_estimate {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    {b : ℝ} (ext : ∀ x, b < x → V x = 0) {p : ℂ} (hp : 0 < p.im)
    (hF : (jost (continuous_primitive loc) p b).y 0 ≠ 0) :
    ∃ A : ℝ, 0<A ∧ ∀ (f : ℝ→ℂ) (hf : Continuous f) (hc : HasCompactSupport f),
      let F := (hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) hc).toLp f
      ∃ u : HalfLineSpace, (u,p^2 • u + F) ∈ (PaperGreen.hamiltonian V hv).graph ∧
        ‖u‖ ≤ A*‖F‖ ∧ (u : ℝ→ℂ) =ᵐ[halfLineMeasure] fun x =>
          ∫ y in Ioi (0:ℝ), kernel (continuous_primitive loc) b p x y*f y := by
  obtain ⟨C,hC,hK⟩ := kernel_exponential_bound loc ext hp hF
  obtain ⟨M,hM,row⟩ := PaperSchur.row_bound hp
  refine ⟨C*M,mul_pos hC hM,fun f hf hc => ?_⟩
  obtain ⟨u,hu,rep⟩ := measurable_kernel_graph loc hv ext hp hF hf hc
  exact ⟨u,hu,PaperSchur.norm_le hp hC hM row hK hf hc u rep,rep⟩

end ABCFormal.PaperMeasurableTransfer
