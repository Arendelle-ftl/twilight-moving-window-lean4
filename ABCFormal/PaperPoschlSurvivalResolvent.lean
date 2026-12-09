import ABCFormal.MovingUnitaryResolvent
import ABCFormal.PoschlSurvivalResolvent
import ABCFormal.PoschlCapGreenFourier
import ABCFormal.PaperPoschlResolvent
import Mathlib.Analysis.Complex.AbsMax

/-! Absolute spatial domination of doubly projected open resolvents, up to
and including the threshold. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Complex MeasureTheory Set Filter Twilight Metric
open scoped Topology

set_option maxHeartbeats 900000 in
/-- A single exponential spatial majorant for the regular solution on a
strip of momenta. The maximum-modulus principle removes the spurious
singularity of its opposite-Jost representation at zero. -/
theorem regular_strip_bound {g : ℝ} (hg : 0 ≤ g) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℂ, |p.im| < 1/2 → ∀ x : ℝ, 0 ≤ x →
      ‖(jostTransfer g B).s (p^2) x‖ ≤ C*Real.exp x := by
  obtain ⟨K,hK,hJ⟩ := full_profile_bound hg B
  refine ⟨4*K^2, by positivity, ?_⟩
  have outer (p : ℂ) (hs : |p.im|<1/2) (hn : (1/4:ℝ) ≤ ‖p‖) (x : ℝ) (hx : 0≤x) :
      ‖(jostTransfer g B).s (p^2) x‖ ≤ 4*K^2*Real.exp x := by
    have hp : p ≠ 0 := norm_pos_iff.mp (by linarith)
    have ha := (abs_lt.mp hs).1.le
    have hb : -(1/2:ℝ) ≤ (-p).im := by rw [Complex.neg_im]; linarith [(abs_lt.mp hs).2]
    have j0 (z : ℂ) (hz : -(1/2:ℝ) ≤ z.im) : ‖rightJost g B z 0‖ ≤ K := by simpa using hJ z hz 0 le_rfl
    rw [← pairRegular_eq_transfer hg B x hs hp, pairRegular, norm_div, norm_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_ofNat]
    apply (div_le_iff₀ (by positivity : 0 < 2*‖p‖)).mpr
    have h₁ := mul_le_mul (j0 _ hb) (hJ p ha x hx) (norm_nonneg _) hK
    have h₂ := mul_le_mul (j0 _ ha) (hJ (-p) hb x hx) (norm_nonneg _) hK
    have hsum := (norm_sub_le (rightJost g B (-p) 0 * rightJost g B p x)
      (rightJost g B p 0 * rightJost g B (-p) x)).trans (by
        simpa only [norm_mul] using add_le_add h₁ h₂)
    have hc : 0 ≤ 4*K^2*Real.exp x := by positivity
    linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ 2*‖p‖ by linarith) hc]
  intro p hs x hx
  by_cases hp : (1/4:ℝ) ≤ ‖p‖
  · exact outer p hs hp x hx
  have hr : (0:ℝ) < 1/4 := by norm_num
  have df : Differentiable ℂ (fun w : ℂ => (jostTransfer g B).s (w^2) x) :=
    fun w => ((jostTransfer g B).analytic (w^2) x hx).1.differentiableAt.comp (f := fun k : ℂ => k^2) w
      (differentiableAt_id.pow 2)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w : ℂ => (jostTransfer g B).s (w^2) x)
    (U:=ball (0:ℂ) (1/4)) (z := p)
    isBounded_ball df.diffContOnCl
  · intro z hz
    rw [frontier_ball (0:ℂ) hr.ne'] at hz
    have hn : ‖z‖ = (1/4:ℝ) := mem_sphere_zero_iff_norm.mp hz
    exact outer z (by linarith [Complex.abs_im_le_norm z]) hn.ge x hx
  · exact subset_closure (by simpa [Metric.mem_ball] using lt_of_not_ge hp)

/-- Canonical scalar pairing, including the removable momentum-zero value. -/
def projectedResolvent (g B : ℝ) (ψ : ℝ → ℝ) (p : ℂ) : ℂ :=
  ∫ z : ℝ × ℝ, (ψ z.1:ℂ) * canonicalGreen g B p z.1 z.2 * (ψ z.2:ℂ)
    ∂halfLineMeasure.prod halfLineMeasure

private theorem quadrant_positive :
    ∀ᵐ z : ℝ×ℝ ∂halfLineMeasure.prod halfLineMeasure, 0 < z.1 ∧ 0 < z.2 := by
  exact ae_positive_quadrant

private theorem projected_measurable {g : ℝ} (hg : 0 ≤ g) (B : ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) {p : ℂ} (hs : |p.im| < 1/2) :
    AEStronglyMeasurable (fun z : ℝ×ℝ => (ψ z.1:ℂ) * canonicalGreen g B p z.1 z.2 * (ψ z.2:ℂ))
      (halfLineMeasure.prod halfLineMeasure) := by
  have cS := (jostTransfer g B).joint.comp
    ((continuous_const (y:=p^2)).prodMk (continuous_fst.min continuous_snd))
  have cJ : Continuous (rightJost g B p) := continuous_iff_continuousAt.mpr fun x =>
    (gauss_schrodinger_halfPlane hg B x (by linarith [(abs_lt.mp hs).1])).1.continuousAt
  have cw := Complex.continuous_ofReal.comp hψ
  exact ((cw.comp continuous_fst).mul ((cS.mul (cJ.comp (continuous_fst.max continuous_snd))).div_const _)
    |>.mul (cw.comp continuous_snd)).aestronglyMeasurable

/-- Local denominator control and one common full-quadrant majorant in a
neighborhood of any regular momentum, including zero. -/
theorem projected_dominating {g : ℝ} (hg : 0 ≤ g) (B : ℝ) (ψ : ℝ → ℝ)
    {p : ℂ} (hs : |p.im| < 1/2) (hF : rightJost g B p 0 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℂ in 𝓝 p, ∀ᵐ z : ℝ×ℝ ∂halfLineMeasure.prod halfLineMeasure,
      ‖(ψ z.1:ℂ)*canonicalGreen g B k z.1 z.2*(ψ z.2:ℂ)‖ ≤
        C*((Real.exp z.1*‖ψ z.1‖)*(Real.exp z.2*‖ψ z.2‖)) := by
  obtain ⟨R,hR,hr⟩ := regular_strip_bound hg B
  obtain ⟨K,hK,hk⟩ := full_profile_bound hg B
  let m := ‖rightJost g B p 0‖/2
  have hm : 0<m := half_pos (norm_pos_iff.mpr hF)
  refine ⟨R*K/m, by positivity, ?_⟩
  have hc := (rightJost_analytic_halfPlane hg B 0 (by linarith [(abs_lt.mp hs).1])).continuousAt.norm
  filter_upwards [(Complex.continuous_im.abs.continuousAt (x:=p)).eventually_lt_const hs,
    hc.eventually_const_lt (show m < ‖rightJost g B p 0‖ from half_lt_self (norm_pos_iff.mpr hF))]
    with k hstrip hlow
  filter_upwards [quadrant_positive] with z ⟨hx,hy⟩
  have h₁ := hr k hstrip _ (le_min hx.le hy.le)
  have h₂ := hk k (abs_lt.mp hstrip).1.le _ (hx.le.trans (le_max_left z.1 z.2))
  have hprod := mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hR (Real.exp_pos _).le)
  have hh := div_le_div₀ (mul_nonneg (mul_nonneg hR (Real.exp_pos _).le)
    (mul_nonneg hK (Real.exp_pos _).le)) hprod hm hlow.le
  simp only [canonicalGreen,norm_mul,norm_div,Complex.norm_real]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (norm_nonneg _)).trans_eq
  have he : Real.exp (min z.1 z.2)*Real.exp (max z.1 z.2) = Real.exp z.1*Real.exp z.2 := by
    rw [←Real.exp_add,←Real.exp_add,min_add_max]
  linear_combination (R*K*‖ψ z.1‖*‖ψ z.2‖/m)*he

theorem projected_integrable {g : ℝ} (hg : 0 ≤ g) (B : ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hi : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0))
    {p : ℂ} (hs : |p.im|<1/2) (hF : rightJost g B p 0 ≠ 0) :
    Integrable (fun z : ℝ×ℝ => (ψ z.1:ℂ)*canonicalGreen g B p z.1 z.2*(ψ z.2:ℂ))
      (halfLineMeasure.prod halfLineMeasure) := by
  obtain ⟨C,_,h⟩ := projected_dominating hg B ψ hs hF
  exact ((hi.mul_prod hi).const_mul C).mono' (projected_measurable hg B hψ hs) h.self_of_nhds

theorem projected_continuousAt {g : ℝ} (hg : 0 ≤ g) (B : ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hi : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0))
    {p : ℂ} (hs : |p.im|<1/2) (hF : rightJost g B p 0 ≠ 0) :
    ContinuousAt (projectedResolvent g B ψ) p := by
  obtain ⟨C,_,hb⟩ := projected_dominating hg B ψ hs hF
  apply continuousAt_of_dominated (bound:=fun z : ℝ×ℝ =>
    C*((Real.exp z.1*‖ψ z.1‖)*(Real.exp z.2*‖ψ z.2‖)))
  · filter_upwards [(Complex.continuous_im.abs.continuousAt (x:=p)).eventually_lt_const hs] with k hk
    exact projected_measurable hg B hψ hk
  · exact hb
  · exact (hi.mul_prod hi).const_mul C
  · filter_upwards [quadrant_positive] with z hz
    have hu := (((jostTransfer g B).analytic (p^2) (min z.1 z.2) (le_min hz.1.le hz.2.le)).1.comp
      (f:=fun k : ℂ => k^2) (analyticAt_id.pow 2)).continuousAt
    have hj (x : ℝ) := (rightJost_analytic_halfPlane hg B x (by linarith [(abs_lt.mp hs).1])).continuousAt
    exact (continuousAt_const.mul ((hu.mul (hj _)).div (hj 0) hF)).mul continuousAt_const

theorem projected_eq_survival (q B : ℝ) (ψ : ℝ → ℝ) {p : ℂ}
    (hs : |p.im|<1/2) (hp : p≠0) :
    projectedResolvent (q^2) B ψ p = survivalResolvent q B p ψ := by
  unfold projectedResolvent survivalResolvent pairGreen canonicalGreen
  simp_rw [pairRegular_eq_transfer (sq_nonneg q) B _ hs hp]
  rfl

/-- The canonical projected kernel jump at any nonzero physical energy. -/
theorem projected_jump {g : ℝ} (hg : 0 ≤ g) (B : ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hi : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0))
    {r : ℝ} (_hr : 0 < r) :
    (projectedResolvent g B ψ (r:ℂ)-projectedResolvent g B ψ (-(r:ℂ)))/(2*(Real.pi:ℂ)*I) =
      greenProjection g B ψ (r:ℂ) := by
  have hp : |(r:ℂ).im| < 1/2 := by norm_num
  have hm : |(-(r:ℂ)).im| < 1/2 := by norm_num
  have h₁ := projected_integrable hg B hψ hi hp (rightJost_ne_real hg B r 0)
  have h₂ := projected_integrable hg B hψ hi hm (by simpa using rightJost_ne_real hg B (-r) 0)
  unfold projectedResolvent greenProjection
  rw [←integral_sub h₁ h₂,←integral_div]
  have he := integral_prod _ ((h₁.sub h₂).div_const (2*(Real.pi:ℂ)*I))
  simp only [Pi.sub_apply] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- Fubini identifies the Hilbert-space scalar pairing of a Green solution
with the full quadrant integral. -/
theorem projected_inner {g : ℝ} (hg : 0 ≤ g) (B : ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hi : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0))
    (h₂ : MemLp (fun x => (ψ x:ℂ)) 2 halfLineMeasure)
    {p : ℂ} (hs : |p.im|<1/2) (hF : rightJost g B p 0 ≠ 0) {u : HalfLineSpace}
    (hu : (u : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x =>
      ∫ y in Ioi (0:ℝ), canonicalGreen g B p x y*(ψ y:ℂ)) :
    @inner ℂ HalfLineSpace _ (h₂.toLp _) u = projectedResolvent g B ψ p := by
  rw [L2.inner_def,projectedResolvent,integral_prod _ (projected_integrable hg B hψ hi hs hF)]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp,hu] with x hx hy
  rw [RCLike.inner_apply',hx,hy,Complex.conj_ofReal,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- The Hilbert-space resolvent of the full normalized preparation agrees
with the outgoing doubled Green pairing on the physical sheet. -/
theorem projected_actual_resolvent {g : ℝ} (hg : 0 ≤ g) (B : ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hi : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0))
    (h₂ : MemLp (fun x => (ψ x:ℂ)) 2 halfLineMeasure)
    {p : ℂ} (hp : 0<p.im) (him : p.im<1/2) (hz : (p^2).im ≠ 0) :
    @inner ℂ HalfLineSpace _ (h₂.toLp _) (MovingEvolution.halfLineResolvent
      (MovingEvolution.DirichletFamily.fixed _ (scatteringPotential_memLp hg B)) 0 (p^2)
      hz (h₂.toLp _)) = projectedResolvent g B ψ p := by
  obtain ⟨u,hG,hu⟩ := canonical_green_integrable_resolvent hg B hp him hz hψ h₂ hi
  let V := MovingEvolution.DirichletFamily.fixed _ (scatteringPotential_memLp hg B)
  have hOp : MovingEvolution.closedHalfLineHamiltonian V 0 =
      PaperGreen.hamiltonian _ (scatteringPotential_memLp hg B) :=
    MovingEvolution.closedHalfLineHamiltonian_eq V 0
  rw [←hOp] at hG
  obtain ⟨v,hv,h⟩ := (MovingEvolution.closedHalfLineHamiltonian V 0).mem_graph_iff.mp hG
  have eq := (MovingEvolution.halfLineResolvent_unique V 0 (p^2) hz (h₂.toLp _) v
    (by rw [hv,h]; module)).trans hv
  rw [eq]
  exact projected_inner hg B hψ hi h₂ (abs_lt.mpr ⟨by linarith,him⟩)
    (jost_nonreal_physical hg B hp hz) hu

end ABCFormal.PoschlSeries
