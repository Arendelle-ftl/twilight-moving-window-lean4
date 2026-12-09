import ABCFormal.PoschlTransfer
import ABCFormal.PoschlMass

/-! The first Gauss parameter singularity is at Im p = -1.  On any closed
half-plane above that line the coefficients admit a uniform bound.  The
same estimate controls every Euler derivative on smaller spatial discs. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set
open scoped Topology

private def halfPlaneMajor (g δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => halfPlaneMajor g δ n * numerator g n /
      (((n:ℝ)+1)*((n:ℝ)+δ))

private theorem major_nonneg' {g δ : ℝ} (hg : 0 ≤ g) (hδ : 0 < δ) (n : ℕ) :
    0 ≤ halfPlaneMajor g δ n := by
  induction n with
  | zero => simp [halfPlaneMajor]
  | succ n ih =>
    have hN : 0 ≤ numerator g n := by unfold numerator; positivity
    exact div_nonneg (mul_nonneg ih hN) (by positivity)

private theorem denominator_bound (n : ℕ) (p : ℂ) :
    (n:ℝ) + 1 + p.im ≤ ‖(n:ℂ)+1-Complex.I*p‖ := by
  simpa [Complex.mul_re] using Complex.re_le_norm ((n:ℂ)+1-Complex.I*p)

private theorem halfPlane_bound {g δ : ℝ} (hg : 0 ≤ g) (hδ : 0 < δ)
    {p : ℂ} (hp : δ ≤ 1+p.im) (n : ℕ) : ‖coeff g p n‖ ≤ halfPlaneMajor g δ n := by
  induction n with
  | zero => simp [coeff,halfPlaneMajor]
  | succ n ih =>
    have hd : (n:ℝ)+δ ≤ ‖(n:ℂ)+1-Complex.I*p‖ := by linarith [denominator_bound n p]
    have hn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by norm_cast
    have hN : 0 ≤ numerator g n := by unfold numerator; positivity
    rw [coeff,halfPlaneMajor,norm_div,norm_mul,norm_mul,hn,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hN]
    exact (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hN)
      (by positivity) (mul_le_mul_of_nonneg_left hd (by positivity))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih hN) (by positivity))

/-- Uniform in momentum, including unbounded real part. The number δ is the
distance of the closed half-plane from the first parameter singularity. -/
theorem gauss_coeff_uniform {g δ : ℝ} (hg : 0 ≤ g) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ (p : ℂ), δ ≤ 1+p.im → ∀ n, ‖coeff g p n‖ ≤ M := by
  obtain ⟨N,hN⟩ := exists_nat_ge (g/δ)
  let M := ∑ j ∈ Finset.range (N+1), halfPlaneMajor g δ j
  have low (j : ℕ) (hj : j ≤ N) : halfPlaneMajor g δ j ≤ M :=
    Finset.single_le_sum (f := halfPlaneMajor g δ) (fun i _ => major_nonneg' hg hδ i)
      (Finset.mem_range.mpr (by omega : j < N+1))
  have allN (n : ℕ) : halfPlaneMajor g δ n ≤ M := by
    induction n with
    | zero => exact low 0 (Nat.zero_le _)
    | succ n ih =>
      by_cases h : n+1 ≤ N
      · exact low _ h
      · have hn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
        have hNg := (div_le_iff₀ hδ).mp (hN.trans hn)
        have hrat : numerator g n ≤ ((n:ℝ)+1)*((n:ℝ)+δ) := by
          unfold numerator
          nlinarith
        apply le_trans _ ih
        rw [halfPlaneMajor]
        exact (div_le_iff₀ (by positivity)).mpr
          (mul_le_mul_of_nonneg_left hrat (major_nonneg' hg hδ _))
  exact ⟨M,fun p hp n => (halfPlane_bound hg hδ hp n).trans (allN n)⟩

private theorem coeff_diff_halfPlane (g δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ => coeff g p n) {p : ℂ | δ < 1+p.im} := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    apply (ih.mul (differentiableOn_const _)).div
      ((differentiableOn_const _).mul ((differentiableOn_const _).sub
        ((differentiableOn_const _).mul differentiableOn_id)))
    intro p hp
    change δ < 1+p.im at hp
    have hsucc : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_ne_zero hsucc
    change (n:ℂ)+1-Complex.I*p ≠ 0
    exact norm_pos_iff.mp (by linarith [denominator_bound n p,Nat.cast_nonneg (α:=ℝ) n])

private theorem powers_summable (j : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n:ℝ)^j*r^n) := by
  exact_mod_cast summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) j
    (r:=r) (by simpa [Real.norm_eq_abs,abs_of_nonneg hr])

/-- A summable majorant for the Gauss terms and all Euler derivatives,
simultaneously for δ ≤ 1+Im p and |w| ≤ r. -/
theorem gauss_uniform_moments {g δ r : ℝ} (hg : 0 ≤ g) (hδ : 0 < δ)
    (hr : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    ∃ U : ℕ → ℝ, Summable U ∧ ∀ (p w : ℂ), δ ≤ 1+p.im → ‖w‖ ≤ r →
      ∀ n, ‖term j g p w n‖ ≤ U n := by
  obtain ⟨K,hK⟩ := gauss_coeff_uniform hg hδ
  refine ⟨fun n => ((n:ℝ)^j*r^n)*K,(powers_summable j hr hr1).mul_right K,?_⟩
  intro p w hp hw n
  simp only [term,norm_mul,norm_pow,Complex.norm_natCast]
  rw [mul_right_comm]
  have hpow := pow_le_pow_left₀ (norm_nonneg w) hw n
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) (hK p hp n)
    (norm_nonneg _) (by positivity)

/-- Holomorphy of every Euler derivative in momentum throughout Im p > -1. -/
theorem gauss_moment_analytic {g : ℝ} (hg : 0 ≤ g) {p w : ℂ}
    (hp : -1 < p.im) (hw : ‖w‖ < 1) (j : ℕ) :
    AnalyticAt ℂ (fun k => moment j g k w) p := by
  let δ := (1+p.im)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let D := {k : ℂ | δ < 1+k.im}
  have ho : IsOpen D := isOpen_lt continuous_const (continuous_const.add Complex.continuous_im)
  obtain ⟨U,hU,hb⟩ := gauss_uniform_moments hg hδ (norm_nonneg w) hw j
  have hh : DifferentiableOn ℂ (fun k => moment j g k w) D := by
    apply Complex.differentiableOn_tsum_of_summable_norm hU (fun n => ?_) ho
    · intro n k hk
      exact hb k w (le_of_lt hk) le_rfl n
    · exact ((differentiableOn_const _).mul (coeff_diff_halfPlane g δ hδ n)).mul
        (differentiableOn_const _)
  exact hh.analyticAt (ho.mem_nhds (show p ∈ D by change δ < 1+p.im; dsimp [δ]; linarith))

theorem rightJost_analytic_halfPlane {g : ℝ} (hg : 0 ≤ g) (B x : ℝ)
    {p : ℂ} (hp : -1 < p.im) : AnalyticAt ℂ (fun k => rightJost g B k x) p := by
  apply AnalyticAt.mul
  · exact (Complex.differentiable_exp.analyticAt _).comp
      ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)
  · have hw : ‖(wallArgument B x : ℂ)‖ < 1 := by
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wallArgument_mem B x).1]
        using (wallArgument_mem B x).2
    simpa only [moment_zero] using gauss_moment_analytic hg hp hw 0

open Complex

private theorem slope_analytic_halfPlane {g : ℝ} (hg : 0 ≤ g) (B x : ℝ)
    {p : ℂ} (hp : -1 < p.im) : AnalyticAt ℂ (fun k => rightJostSlope g B k x) p := by
  have hw : ‖(wallArgument B x:ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wallArgument_mem B x).1]
      using (wallArgument_mem B x).2
  change AnalyticAt ℂ (fun t => Complex.exp (I*t*x) * (I*t*moment 0 g t (wallArgument B x) +
    (2*((wallArgument B x:ℂ)-1))*moment 1 g t (wallArgument B x))) p
  exact ((Complex.differentiable_exp.analyticAt _).comp
    ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)).mul
    (((analyticAt_const.mul analyticAt_id).mul (gauss_moment_analytic hg hp hw 0)).add
      (analyticAt_const.mul (gauss_moment_analytic hg hp hw 1)))

/-- Initial-value representation on the entire open half-plane. -/
theorem gauss_transfer_halfPlane {g : ℝ} (hg : 0≤g) (B x : ℝ) {p : ℂ} (hp : -1<p.im) :
    let T := jostTransfer g B
    (rightJost g B p x,rightJostSlope g B p x) =
    (T.c (p^2) x*rightJost g B p 0 + T.s (p^2) x*rightJostSlope g B p 0,
      T.dc (p^2) x*rightJost g B p 0 + T.ds (p^2) x*rightJostSlope g B p 0) := by
  let T := jostTransfer g B
  let D := {k : ℂ | (-1:ℝ)<k.im}
  let F := fun p => (rightJost g B p x,rightJostSlope g B p x)
  let H := fun p : ℂ => (T.c (p^2) x*rightJost g B p 0 + T.s (p^2) x*rightJostSlope g B p 0,
      T.dc (p^2) x*rightJost g B p 0 + T.ds (p^2) x*rightJostSlope g B p 0)
  have aF : AnalyticOnNhd ℂ F D := fun k hk =>
    (rightJost_analytic_halfPlane hg B x hk).prod (slope_analytic_halfPlane hg B x hk)
  have aH : AnalyticOnNhd ℂ H D := by
    intro k hk
    have j := rightJost_analytic_halfPlane hg B 0 hk
    have d := slope_analytic_halfPlane hg B 0 hk
    have h (Y : ℂ × ℂ) : AnalyticAt ℂ (fun t : ℂ => initialTransfer (scatteringPotential g B) Y (t^2) x) k := (initialTransfer_analytic (continuous_const.div ((Real.continuous_cosh.comp (continuous_id.sub continuous_const)).pow 2) (fun y => pow_ne_zero 2 (Real.cosh_pos (y-B)).ne')) Y (k^2) x).comp (f:=fun t : ℂ => t^2) (analyticAt_id.pow 2)
    have H1 (Y : ℂ × ℂ) := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (h Y)
    have H2 (Y : ℂ × ℂ) := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (h Y)
    exact (((H1 (1,0)).mul j).add ((H1 (0,1)).mul d)).prod
      (((H2 (1,0)).mul j).add ((H2 (0,1)).mul d))
  have eq : F =ᶠ[𝓝 (0:ℂ)] H := by
    have nh : {k : ℂ | -(1/2:ℝ)<k.im} ∈ 𝓝 (0:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by norm_num)
    filter_upwards [nh] with t ht
    exact jost_repr_strip hg B x ht
  exact aF.eqOn_of_preconnected_of_eventuallyEq aH (convex_halfSpace_im_gt _).isPreconnected
    (show (0:ℂ)∈D by norm_num [D]) eq hp

/-- The Gauss sum and its derivative solve the Schrödinger equation at
every real position and every momentum with Im p > -1. -/
theorem gauss_schrodinger_halfPlane {g : ℝ} (hg : 0 ≤ g) (B x : ℝ)
    {p : ℂ} (hp : -1 < p.im) :
    HasDerivAt (rightJost g B p) (rightJostSlope g B p x) x ∧
    HasDerivAt (rightJostSlope g B p)
      (((scatteringPotential g B x : ℂ) - p^2)*rightJost g B p x) x := by
  let T := jostTransfer g B
  let J := rightJost g B p 0
  let D := rightJostSlope g B p 0
  have hf (y : ℝ) : rightJost g B p y = T.c (p^2) y*J + T.s (p^2) y*D :=
    congrArg Prod.fst (gauss_transfer_halfPlane hg B y hp)
  have hd (y : ℝ) : rightJostSlope g B p y = T.dc (p^2) y*J + T.ds (p^2) y*D :=
    congrArg Prod.snd (gauss_transfer_halfPlane hg B y hp)
  obtain ⟨hs,hds,hc,hdc⟩ := T.ode (p^2) x
  constructor
  · rw [hd x,funext hf]
    exact (hc.mul_const J).add (hs.mul_const D)
  · rw [hf x,funext hd]
    exact ((hdc.mul_const J).add (hds.mul_const D)).congr_deriv (by ring)

theorem gauss_outgoing_halfPlane {g : ℝ} (hg : 0 ≤ g) (B : ℝ)
    {p : ℂ} (hp : -1 < p.im) :
    Tendsto (fun x : ℝ => rightJost g B p x / Complex.exp (Complex.I*p*x))
      atTop (𝓝 1) := by
  let δ := 1 + p.im
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨K,hK⟩ := gauss_coeff_uniform hg hδ
  have hK0 := (norm_nonneg (coeff g p 0)).trans (hK p le_rfl 0)
  have hc : ContinuousOn (profile g p) {w | ‖w‖ ≤ 1/2} := by
    apply continuousOn_tsum (u := fun n : ℕ => K*(1/2 : ℝ)^n)
    · intro n; exact continuousOn_const.mul (continuousOn_id.pow _)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K
    · intro n w hw
      rw [norm_mul,norm_pow]
      exact mul_le_mul (hK p le_rfl n) (pow_le_pow_left₀ (norm_nonneg w) hw _)
        (by positivity) hK0
  have h0 : ContinuousAt (profile g p) 0 :=
    hc.continuousAt (continuous_norm.continuousAt.eventually_le_const (by norm_num))
  have hw := Complex.continuous_ofReal.continuousAt.tendsto.comp (wallArgument_atTop B)
  have hl := h0.tendsto.comp (show Tendsto (fun x : ℝ => (wallArgument B x : ℂ))
    atTop (𝓝 0) by simpa [Function.comp_def] using hw)
  simpa [rightJost,Complex.exp_ne_zero,profile_spatial_zero,Function.comp_def] using hl

end ABCFormal.PoschlSeries

namespace ABCFormal.PoschlTeller
open MeasureTheory Set Real

/-- Tail mass with its explicit energy constant, at every cut before the cap. -/
theorem capped_mass_tail {q c T E : ℝ} {ψ dψ : ℝ → ℝ}
    (hc : 0<c) (hq : 0<q) (hT : 0≤T) (hB : T ≤ log (c*q))
    (h : PreparedEnergy ψ dψ (cappedPotential q (log (c*q))) E) :
    (exp T/c)^2*(∫ x in Ioi T, ψ x^2) ≤
      ∫ x in Ioi (0:ℝ), cappedPotential q (log (c*q)) x * ψ x^2 := by
  have hsub : Ioi T ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hT
  rw [← integral_const_mul]
  apply le_trans (setIntegral_mono_on ((h.mass_int.mono_set hsub).const_mul _)
    (h.pot_int.mono_set hsub) measurableSet_Ioi (fun x hx =>
      mul_le_mul_of_nonneg_right (capped_tail_floor hc hq hB hx.le) (sq_nonneg _)))
  apply setIntegral_mono_set h.pot_int _ (Filter.Eventually.of_forall (fun _ hx => hsub hx))
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  exact mul_nonneg (h.pot_nonneg x hx.le) (sq_nonneg _)

theorem capped_energy_lower {q c E e : ℝ} {ψ dψ : ℝ → ℝ}
    (hc : 0<c) (hq : 0<q) (hB : 0 ≤ log (c*q))
    (h : PreparedEnergy ψ dψ (cappedPotential q (log (c*q))) E)
    (he : (∫ x in Ioi (0:ℝ), (dψ x)^2) +
        (∫ x in Ioi (0:ℝ), cappedPotential q (log (c*q)) x*(ψ x)^2) = e) :
    (1/c)^2 ≤ e := by
  have ht := capped_mass_tail hc hq le_rfl hB h
  rw [Real.exp_zero,h.normalized,mul_one] at ht
  rw [← he]
  exact ht.trans (le_add_of_nonneg_left (integral_nonneg fun x => sq_nonneg (dψ x)))

end ABCFormal.PoschlTeller
