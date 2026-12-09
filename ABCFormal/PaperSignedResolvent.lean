import ABCFormal.PaperSignedKernel
import ABCFormal.PaperDenseInverse
import ABCFormal.PaperPhysicalResolvent

/-! The physical-sheet Green operator for a compactly supported bounded
real potential of either sign, including negative real energies between its
eigenvalues. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Complex MeasureTheory Filter Set Twilight
open scoped ENNReal

theorem signed_negative_resolvent_kernel {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) {b : ℝ}
    (ext : ∀ x, b < x → V x=0) {p : ℂ} (hp : 0 < p.im) (hr : (p^2).im=0)
    (hF : (jost (continuous_primitive loc) p b).y 0 ≠ 0) :
    ∃ R : HalfLineSpace →L[ℂ] HalfLineSpace,
      (∀ f u : HalfLineSpace, (u,p^2 • u+f) ∈ (PaperGreen.hamiltonian V hv).graph ↔ u=R f) ∧
      ∀ (f : ℝ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f),
        let F := (hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) hc).toLp f
        (R F : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x =>
          ∫ y in Ioi (0:ℝ), kernel (continuous_primitive loc) b p x y*f y := by
  obtain ⟨C,hC,h⟩ := kernel_compact_estimate loc hv ext hp hF
  have realE : ((p^2).re:ℂ)=p^2 := Complex.ext rfl (by simpa using hr.symm)
  obtain ⟨R,_,hR⟩ := PaperDenseInverse.inverse_of_core_estimate (realization hv) (p^2).re C hC (by
    intro f hf hc
    obtain ⟨u,H,bd,_⟩ := h f hf hc
    refine ⟨u, ?_, bd⟩
    rw [realE]
    exact H)
  change ∀ f u : HalfLineSpace, (u,((p^2).re:ℂ) • u+f) ∈ (PaperGreen.hamiltonian V hv).graph ↔ u=R f at hR
  rw [realE] at hR
  refine ⟨R,hR,?_⟩
  intro f hf hc
  let F := (hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) hc).toLp f
  obtain ⟨u,H,_,rep⟩ := h f hf hc
  have hu : u=R F := (hR F u).mp H
  change (R F : ℝ → ℂ) =ᵐ[halfLineMeasure] _
  rw [←hu]
  exact rep

/-- The wall function vanishes on the open physical sheet exactly when the
closed operator has no bounded, everywhere-defined two-sided inverse there. -/
theorem physical_inverse_iff {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure) {b : ℝ} (hb : 0<b)
    (ext : ∀ x, b<x → V x=0) {p : ℂ} (hp : 0<p.im) :
    (∃ R : HalfLineSpace →L[ℂ] HalfLineSpace, ∀ f u : HalfLineSpace,
      (u,p^2 • u+f) ∈ (PaperGreen.hamiltonian V hv).graph ↔ u=R f) ↔
      (jost (continuous_primitive loc) p b).y 0 ≠ 0 := by
  constructor
  · rintro ⟨R,hR⟩ hz
    obtain ⟨v,hv0,H⟩ := upper_zero_eigenvector loc hv hb ext hp hz
    have hg : ((v:HalfLineSpace),p^2 • (v:HalfLineSpace)+0) ∈ (PaperGreen.hamiltonian V hv).graph :=
      (PaperGreen.hamiltonian V hv).mem_graph_iff.mpr ⟨v,rfl,by simpa using H⟩
    exact hv0 (((hR 0 _).mp hg).trans (map_zero R))
  · intro hF
    by_cases h : (p^2).im=0
    · obtain ⟨R,H,_⟩ := signed_negative_resolvent_kernel loc hv ext hp h hF
      exact ⟨R,H⟩
    exact nonreal_inverse hv h

end ABCFormal.PaperMeasurableTransfer
