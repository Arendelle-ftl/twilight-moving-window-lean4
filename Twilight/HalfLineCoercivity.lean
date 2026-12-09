import Twilight.HalfLineRealization
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Energy and coercivity of the concrete closed half-line Hamiltonian

These results concern the graph closure already constructed from the smooth
Dirichlet differential core. They do not assume that its domain is the adjoint
domain, or claim surjectivity of the shifted operator.
-/

noncomputable section
open MeasureTheory Filter Function
open scoped Topology ContDiff
namespace Twilight

/-- The first Green identity, with both actual boundary terms zero. -/
theorem halfLine_dirichlet_energy {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hf0 : f 0 = 0) :
    (∫ x, star (f x) * (-deriv (deriv f) x) ∂halfLineMeasure) =
      ((∫ x, Complex.normSq (deriv f x) ∂halfLineMeasure : ℝ) : ℂ) := by
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hf'' := (contDiff_infty_iff_deriv.mp hf').2
  have hdf (x : ℝ) : HasDerivAt (fun y => star (f y)) (star (deriv f x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      ((hf.differentiable (by simp) x).hasDerivAt)
  have hc : Continuous (fun x => star (f x) * deriv f x) :=
    hf.continuous.star.mul hf'.continuous
  have hs : HasCompactSupport (fun x => star (f x) * deriv f x) := hfc.deriv.mul_left
  have hi₁ : IntegrableOn (fun x => star (f x) * deriv (deriv f) x) (Set.Ioi 0) :=
    (hf.continuous.star.mul hf''.continuous).integrable_of_hasCompactSupport
      hfc.deriv.deriv.mul_left |>.integrableOn
  have hi₂ : IntegrableOn (fun x => star (deriv f x) * deriv f x) (Set.Ioi 0) :=
    (hf'.continuous.star.mul hf'.continuous).integrable_of_hasCompactSupport
      hfc.deriv.mul_left |>.integrableOn
  have hz : Tendsto (fun x => star (f x) * deriv f x) (𝓝[>] 0) (𝓝 0) := by
    simpa [hf0] using (hc.continuousAt (x := 0)).tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have ht : Tendsto (fun x => star (f x) * deriv f x) atTop (𝓝 0) :=
    hs.is_zero_at_infty.mono_left atTop_le_cocompact
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun x => star (f x)) (u' := fun x => star (deriv f x))
    (v := deriv f) (v' := deriv (deriv f))
    (fun x _ => hdf x) (fun x _ => (hf'.differentiable (by simp) x).hasDerivAt)
    hi₁ hi₂ hz ht
  change (∫ x, star (f x) * deriv (deriv f) x ∂halfLineMeasure) =
    0 - 0 - ∫ x, star (deriv f x) * deriv f x ∂halfLineMeasure at h
  calc
    _ = -(∫ x, star (f x) * deriv (deriv f) x ∂halfLineMeasure) := by
      simp only [mul_neg, integral_neg]
    _ = ∫ x, star (deriv f x) * deriv f x ∂halfLineMeasure := by rw [h]; simp
    _ = _ := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => Complex.normSq_eq_conj_mul_self.symm

/-- The concrete core energy is a sum of the derivative energy and the
nonnegative barrier energy. The representative and its boundary value are
provided by the actual core domain, not assumed spectral data. -/
theorem halfLineCoreHamiltonian_energy (q ell : ℝ)
    (u : (halfLineCoreHamiltonian q ell).domain) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f 0 = 0 ∧
      ((u : HalfLineSpace) : ℝ → ℂ) =ᵐ[halfLineMeasure] f ∧
      Complex.re (@inner ℂ HalfLineSpace _ u (halfLineCoreHamiltonian q ell u)) =
        (∫ x, Complex.normSq (deriv f x) ∂halfLineMeasure) +
          q ^ 2 * ‖barrierProjection ell u‖ ^ 2 := by
  obtain ⟨f, hf, hfc, hf0, huf, hAf⟩ := dirichletCoreOperator_spec u
  refine ⟨f, hf, hfc, hf0, huf, ?_⟩
  have hfree : @inner ℂ HalfLineSpace _ u (dirichletCoreOperator u) =
      ((∫ x, Complex.normSq (deriv f x) ∂halfLineMeasure : ℝ) : ℂ) := by
    rw [L2.inner_def, ← halfLine_dirichlet_energy hf hfc hf0]
    apply integral_congr_ae
    filter_upwards [huf, hAf] with x hx hy
    rw [hx, hy, RCLike.inner_apply']
    rfl
  change Complex.re (@inner ℂ HalfLineSpace _ u
    (halfLinePotential q ell u + dirichletCoreOperator u)) = _
  rw [inner_add_right, hfree, Complex.add_re, Complex.ofReal_re]
  change Complex.re (@inner ℂ HalfLineSpace _ u
    ((q ^ 2 : ℝ) • barrierProjection ell u)) + _ = _
  rw [inner_smul_right_eq_smul, barrierProjection_inner_self]
  simp only [Complex.smul_re, smul_eq_mul, Complex.ofReal_re]
  ring

theorem halfLineCoreHamiltonian_nonneg (q ell : ℝ)
    (u : (halfLineCoreHamiltonian q ell).domain) :
    0 ≤ Complex.re (@inner ℂ HalfLineSpace _ u (halfLineCoreHamiltonian q ell u)) := by
  obtain ⟨f, _, _, _, _, hf⟩ := halfLineCoreHamiltonian_energy q ell u
  rw [hf]
  exact add_nonneg (integral_nonneg fun x => Complex.normSq_nonneg _)
    (mul_nonneg (sq_nonneg q) (sq_nonneg _))

/-- Nonnegativity passes to the actual graph closure. -/
theorem closedHalfLineHamiltonian_nonneg (q ell : ℝ)
    (u : (closedHalfLineHamiltonian q ell).domain) :
    0 ≤ Complex.re (@inner ℂ HalfLineSpace _ u (closedHalfLineHamiltonian q ell u)) := by
  have hu : ((u : HalfLineSpace), closedHalfLineHamiltonian q ell u) ∈
      (halfLineCoreHamiltonian q ell).graph.topologicalClosure := by
    rw [(halfLineCoreHamiltonian_closable q ell).graph_closure_eq_closure_graph]
    exact (closedHalfLineHamiltonian q ell).mem_graph u
  have hc : IsClosed {p : HalfLineSpace × HalfLineSpace |
      0 ≤ Complex.re (@inner ℂ HalfLineSpace _ p.1 p.2)} :=
    isClosed_le continuous_const (Complex.continuous_re.comp (continuous_fst.inner continuous_snd))
  apply closure_minimal (t := {p : HalfLineSpace × HalfLineSpace |
      0 ≤ Complex.re (@inner ℂ HalfLineSpace _ p.1 p.2)}) ?_ hc hu
  intro p hp
  obtain ⟨v, hv, hHv⟩ := ((halfLineCoreHamiltonian q ell).mem_graph_iff).mp hp
  change 0 ≤ Complex.re (@inner ℂ HalfLineSpace _ p.1 p.2)
  rw [← hv, ← hHv]
  exact halfLineCoreHamiltonian_nonneg q ell v

/-- The actual operator H+1, with exactly the domain of the closed H. -/
def shiftedHalfLineHamiltonian (q ell : ℝ) : HalfLineSpace →ₗ.[ℂ] HalfLineSpace :=
  (LinearMap.id : HalfLineSpace →ₗ[ℂ] HalfLineSpace) +ᵥ closedHalfLineHamiltonian q ell

/-- The negative-energy shifted operator has a uniform inverse bound on its
actual range. No surjectivity or self-adjointness is assumed. -/
theorem shiftedHalfLineHamiltonian_coercive (q ell : ℝ)
    (u : (shiftedHalfLineHamiltonian q ell).domain) :
    ‖(u : HalfLineSpace)‖ ≤ ‖shiftedHalfLineHamiltonian q ell u‖ := by
  have hpos := closedHalfLineHamiltonian_nonneg q ell u
  have hb := @re_inner_le_norm ℂ HalfLineSpace _ _ _
    (u : HalfLineSpace) (shiftedHalfLineHamiltonian q ell u)
  have he : Complex.re (@inner ℂ HalfLineSpace _ u (shiftedHalfLineHamiltonian q ell u)) =
      ‖(u : HalfLineSpace)‖ ^ 2 +
        Complex.re (@inner ℂ HalfLineSpace _ u (closedHalfLineHamiltonian q ell u)) := by
    change Complex.re (@inner ℂ HalfLineSpace _ u (u + closedHalfLineHamiltonian q ell u)) = _
    rw [inner_add_right, Complex.add_re]
    congr 1
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (u : HalfLineSpace)).symm
  change Complex.re (@inner ℂ HalfLineSpace _ u (shiftedHalfLineHamiltonian q ell u)) ≤
    ‖(u : HalfLineSpace)‖ * ‖shiftedHalfLineHamiltonian q ell u‖ at hb
  rw [he] at hb
  by_cases hu : ‖(u : HalfLineSpace)‖ = 0
  · simpa only [hu] using norm_nonneg (shiftedHalfLineHamiltonian q ell u)
  have hu' : 0 < ‖(u : HalfLineSpace)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
  nlinarith

/-- The inverse of H+1 contracts distances on its actual range. -/
theorem shiftedHalfLineHamiltonian_dist_le (q ell : ℝ)
    (u v : (shiftedHalfLineHamiltonian q ell).domain) :
    dist (u : HalfLineSpace) v ≤
      dist (shiftedHalfLineHamiltonian q ell u) (shiftedHalfLineHamiltonian q ell v) := by
  have h := shiftedHalfLineHamiltonian_coercive q ell (u - v)
  change ‖(u : HalfLineSpace) - (v : HalfLineSpace)‖ ≤
    ‖(shiftedHalfLineHamiltonian q ell).toFun (u - v)‖ at h
  rw [map_sub] at h
  rw [dist_eq_norm, dist_eq_norm]
  exact h

/-- The range of the actual H+1 is closed. The proof uses its coercive estimate
to obtain convergence of preimages, then the already established closed graph.
Equality of this range with the whole Hilbert space is not asserted. -/
theorem shiftedHalfLineHamiltonian_range_closed (q ell : ℝ) :
    IsClosed (Set.range (shiftedHalfLineHamiltonian q ell)) := by
  apply IsSeqClosed.isClosed
  intro v y hv hlim
  choose u hu using hv
  have hdist (m n : ℕ) : dist (u m : HalfLineSpace) (u n : HalfLineSpace) ≤ dist (v m) (v n) := by
    simpa only [hu] using shiftedHalfLineHamiltonian_dist_le q ell (u m) (u n)
  have hucauchy : CauchySeq (fun n => (u n : HalfLineSpace)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => (hdist m n).trans_lt (hN m hm n hn)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hucauchy
  have hHn (n : ℕ) : closedHalfLineHamiltonian q ell (u n) = v n - (u n : HalfLineSpace) := by
    apply eq_sub_iff_add_eq.mpr
    have h := hu n
    change (u n : HalfLineSpace) + closedHalfLineHamiltonian q ell (u n) = v n at h
    simpa only [add_comm] using h
  have hHlim : Tendsto (fun n => closedHalfLineHamiltonian q ell (u n))
      atTop (𝓝 (y - x)) := by simpa only [hHn] using hlim.sub hx
  have hp : (x, y - x) ∈ (closedHalfLineHamiltonian q ell).graph :=
    (closedHalfLineHamiltonian_closed q ell).mem_of_tendsto (hx.prodMk_nhds hHlim)
      (Eventually.of_forall fun n => (closedHalfLineHamiltonian q ell).mem_graph (u n))
  obtain ⟨w, hw, hHw⟩ := ((closedHalfLineHamiltonian q ell).mem_graph_iff).mp hp
  refine ⟨w, ?_⟩
  change (w : HalfLineSpace) + closedHalfLineHamiltonian q ell w = y
  rw [hw, hHw]
  change x + (y - x) = y
  rw [add_comm x, sub_add_cancel]

end Twilight
