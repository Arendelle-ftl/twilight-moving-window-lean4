import ABCFormal.PaperKernelDensity
import ABCFormal.PaperPoschlResolvent
import ABCFormal.PaperNegativeResolvent

/-! The Gauss outgoing Green kernel represents the resolvent of the open
Dirichlet Pöschl–Teller Hamiltonian on all of L², for every momentum in the
open upper half-plane. Purely imaginary momenta are included: the energy is then
negative and lies in the resolvent set because the potential is nonnegative.
Each kernel row is square integrable because the outgoing solution decays; no
bound uniform in the row is needed. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Complex MeasureTheory Set Filter Twilight MovingGreen
open scoped Topology ENNReal

/-- Each kernel row is square integrable. For `y ≥ x` the row is the regular
solution at `x` times the outgoing solution at `y`, which decays like
`e^{-y Im p}`; only the outgoing solution at `p` is used. -/
theorem canonicalGreen_row_memLp_upper {g : ℝ} (hg : 0 ≤ g) (B : ℝ) {p : ℂ}
    (hp : 0 < p.im) (x : ℝ) :
    MemLp (canonicalGreen g B p x) 2 halfLineMeasure := by
  have hp' : -1 < p.im := by linarith
  have hout := (gauss_outgoing_halfPlane hg B hp').norm
  have htail : ∀ᶠ y : ℝ in atTop,
      ‖rightJost g B p y‖ ≤ 2 * Real.exp (-(p.im * y)) := by
    filter_upwards [hout.eventually_lt_const (show ‖(1 : ℂ)‖ < 2 by simp)] with y hy
    rw [norm_div, norm_exp,
      show (I * p * (y : ℂ)).re = -(p.im * y) by simp [Complex.mul_re]] at hy
    exact ((div_lt_iff₀ (Real.exp_pos _)).mp hy).le
  let A := ‖(jostTransfer g B).s (p^2) x‖
  let D := ‖rightJost g B p 0‖
  apply KernelDensity.memLp_of_exponential_tail (canonicalGreen_row_continuous hg B hp' x)
    hp (C := A * 2 / D)
  filter_upwards [eventually_ge_atTop x, htail] with y hxy hy
  rw [canonicalGreen, min_eq_left hxy, max_eq_right hxy, norm_div, norm_mul]
  change A * ‖rightJost g B p y‖ / D ≤ _
  calc
    A * ‖rightJost g B p y‖ / D ≤ A * (2 * Real.exp (-(p.im * y))) / D :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (norm_nonneg _)) (norm_nonneg _)
    _ = A * 2 / D * Real.exp (-(p.im * y)) := by ring

/-- For every momentum in the open upper half-plane, including the positive
imaginary axis, the outgoing Green kernel represents the resolvent on all of L². -/
theorem canonical_green_resolvent_L2_upper {g : ℝ} (hg : 0 ≤ g) (B : ℝ) {p : ℂ}
    (hp : 0 < p.im) :
    let H := PaperGreen.hamiltonian _ (scatteringPotential_memLp hg B)
    ∃ R : HalfLineSpace →L[ℂ] HalfLineSpace,
      (∀ f u : HalfLineSpace, (u,p^2 • u+f) ∈ H.graph ↔ u=R f) ∧
      ∀ φ : HalfLineSpace, (R φ : ℝ → ℂ) =ᵐ[halfLineMeasure]
        fun x => ∫ y in Ioi (0:ℝ), canonicalGreen g B p x y*φ y := by
  intro H
  have hv := scatteringPotential_memLp hg B
  have pos : ∀ᵐ x ∂halfLineMeasure, 0 ≤ scatteringPotential g B x :=
    ae_of_all _ fun x => div_nonneg hg (sq_nonneg _)
  obtain ⟨R,hR⟩ : ∃ R : HalfLineSpace →L[ℂ] HalfLineSpace,
      ∀ f u : HalfLineSpace, (u,p^2 • u+f) ∈ H.graph ↔ u=R f := by
    by_cases hz : (p^2).im = 0
    · have hRe : p.re = 0 := by rw [pow_two,Complex.mul_im] at hz; nlinarith
      have hneg : (p^2).re < 0 := by rw [pow_two,Complex.mul_re,hRe]; nlinarith
      exact PaperMeasurableTransfer.negative_inverse hv pos hneg
    · exact PaperMeasurableTransfer.nonreal_inverse hv hz
  refine ⟨R,hR,KernelDensity.kernel_rep_of_dense R _
    (fun x _ => canonicalGreen_row_memLp_upper hg B hp x) (fun f hf hc => ?_)⟩
  obtain ⟨u,HG,repr⟩ := canonical_green_resolvent hg B hp hf hc
  rw [← (hR _ u).mp HG]
  exact repr

end ABCFormal.PoschlSeries
