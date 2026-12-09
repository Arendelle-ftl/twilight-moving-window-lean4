import ABCFormal.PoschlEquation
import ABCFormal.PoschlCut
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Spatial Jost differential equation and normalization for the translated
Pöschl–Teller potential. -/

noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set
open scoped Topology

private def W (B x : ℝ) : ℂ := wallArgument B x
private def H (B x : ℝ) : ℂ := 2 * (W B x - 1)
private def E (p : ℂ) (x : ℝ) : ℂ := Complex.exp (Complex.I*p*x)
private def M (j : ℕ) (g B : ℝ) (p : ℂ) (x : ℝ) : ℂ := moment j g p (W B x)

theorem wallArgument_deriv (B x : ℝ) :
    HasDerivAt (wallArgument B) (2 * wallArgument B x * (wallArgument B x - 1)) x := by
  have he := (((hasDerivAt_id x).sub_const B).const_mul 2).exp
  have hden := he.const_add 1
  have hpos : 0 < 1 + Real.exp (2 * (x-B)) := by positivity
  refine ((hasDerivAt_const x (1:ℝ)).div hden (by simpa using hpos.ne')).congr_deriv ?_
  dsimp [wallArgument]
  field_simp
  ring

private theorem W_deriv (B x : ℝ) : HasDerivAt (W B) (W B x * H B x) x := by
  refine (wallArgument_deriv B x).ofReal_comp.congr_deriv ?_
  unfold H W
  push_cast
  ring

private theorem H_deriv (B x : ℝ) : HasDerivAt (H B) (2 * (W B x * H B x)) x :=
  ((W_deriv B x).sub_const 1).const_mul 2

private theorem E_deriv (p : ℂ) (x : ℝ) :
    HasDerivAt (E p) ((Complex.I*p)*E p x) x := by
  have h := ((hasDerivAt_id (x:ℂ)).const_mul (Complex.I*p)).cexp
  change HasDerivAt (fun y : ℝ => Complex.exp (Complex.I*p*y)) _ x
  simpa [E, mul_comm _ (Complex.exp _)] using h.comp_ofReal

private theorem M_deriv {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (B x : ℝ) (j : ℕ) :
    HasDerivAt (M j g B p) (H B x * M (j+1) g B p x) x := by
  obtain ⟨hw0,hw1⟩ := wallArgument_mem B x
  have hw : ‖W B x‖ < 1 := by simpa [W, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0] using hw1
  have hn : W B x ≠ 0 := by
    change (↑(wallArgument B x) : ℂ) ≠ 0
    exact_mod_cast hw0.ne'
  have hm := moment_derivative hg hp hw hn j
  refine (hm.comp_ofReal.scomp x (wallArgument_deriv B x)).congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  change 2 * W B x * (W B x - 1) * (moment (j+1) g p (W B x) / W B x) =
    2 * (W B x - 1) * moment (j+1) g p (W B x)
  field_simp

def rightJostSlope (g B : ℝ) (p : ℂ) (x : ℝ) : ℂ :=
  E p x * (Complex.I*p * M 0 g B p x + H B x * M 1 g B p x)

set_option maxHeartbeats 800000 in
theorem rightJost_hasDerivAt {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (B x : ℝ) : HasDerivAt (rightJost g B p) (rightJostSlope g B p x) x := by
  have h := (E_deriv p x).fun_mul (M_deriv hg hp B x 0)
  change HasDerivAt (fun y : ℝ => Complex.exp (Complex.I*p*y)*profile g p (wallArgument B y)) _ x
  simpa only [rightJostSlope, M, moment_zero, W, E, Nat.zero_add,
    mul_add, mul_assoc, mul_comm (Complex.I*p) (Complex.exp _)] using h

private theorem sech_identity (B x : ℝ) :
    4 * W B x * (1 - W B x) = (1 / Real.cosh (x-B)^2 : ℝ) := by
  unfold W
  norm_cast
  rw [Real.cosh_eq, Real.exp_neg]
  unfold wallArgument
  rw [two_mul, Real.exp_add]
  have hb := Real.exp_pos (x-B)
  have hd : 1 + Real.exp (x-B) * Real.exp (x-B) ≠ 0 := by positivity
  have hc : Real.exp (x-B) + (Real.exp (x-B))⁻¹ ≠ 0 := by positivity
  field_simp [hd, hc, hb.ne']
  ring

/-- The explicit outgoing expression solves f'' = (V-p²) f for every real x
and every complex momentum in the threshold disk. -/
theorem rightJostSlope_hasDerivAt {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (B x : ℝ) : HasDerivAt (rightJostSlope g B p)
      (((g / Real.cosh (x-B)^2 : ℝ) - p^2) * rightJost g B p x) x := by
  have h0 := M_deriv hg hp B x 0
  have h1 := M_deriv hg hp B x 1
  have h := (E_deriv p x).mul ((h0.const_mul (Complex.I*p)).add ((H_deriv B x).mul h1))
  refine h.congr_deriv ?_
  have hw := wallArgument_mem B x
  have hEul := euler_equation hg hp (w := W B x)
    (by simpa [W, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw.1] using hw.2)
  have hid := sech_identity B x
  have hidg : ((g / Real.cosh (x-B)^2 : ℝ) : ℂ) = (g:ℂ) * (4 * W B x * (1-W B x)) := by
    rw [hid]
    push_cast
    ring
  rw [hidg]
  change moment 2 g p (W B x) - Complex.I * p * moment 1 g p (W B x) =
    W B x * (moment 2 g p (W B x) + moment 1 g p (W B x) + g * profile g p (W B x)) at hEul
  change ((Complex.I*p)*E p x)*(Complex.I*p*M 0 g B p x + H B x*M 1 g B p x) +
    E p x*(Complex.I*p*(H B x*M 1 g B p x) +
      ((2*(W B x*H B x))*M 1 g B p x + H B x*(H B x*M 2 g B p x))) =
    ((g:ℂ)*(4*W B x*(1-W B x))-p^2)*(E p x*profile g p (W B x))
  simp only [M, moment_zero, H]
  linear_combination (norm := (ring_nf; simp [Complex.I_sq]))
    4 * E p x * (1 - W B x) * hEul

theorem profile_spatial_zero {g : ℝ} (p : ℂ) : profile g p 0 = 1 := by
  unfold profile
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp [coeff]

theorem profile_spatial_continuousAt_zero {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) :
    ContinuousAt (profile g p) 0 := by
  obtain ⟨K,hK⟩ := major_bounded hg
  have hK0 : 0 ≤ K := by have h := hK 0; simpa [major] using (zero_le_one.trans h)
  have hc : ContinuousOn (profile g p) {w | ‖w‖ ≤ 1/2} := by
    apply continuousOn_tsum (u := fun n : ℕ => K*(1/2 : ℝ)^n)
    · intro n
      exact continuousOn_const.mul (continuousOn_id.pow _)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K
    · intro n w hw
      rw [norm_mul, norm_pow]
      exact mul_le_mul ((coeff_bound hg hp _).trans (hK n))
        (pow_le_pow_left₀ (norm_nonneg w) hw _) (by positivity) hK0
  exact hc.continuousAt (continuous_norm.continuousAt.eventually_le_const (by norm_num))

theorem wallArgument_atTop (B : ℝ) : Tendsto (wallArgument B) atTop (𝓝 0) := by
  have hf : Tendsto (fun x : ℝ => 2*(x-B)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b/2 + B)] with x hx
    linarith
  have he := Real.tendsto_exp_atTop.comp hf
  have hs : Tendsto (fun x : ℝ => 1+Real.exp (2*(x-B))) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atTop.1 he b)] with x hx
    change b ≤ Real.exp (2*(x-B)) at hx
    linarith
  change Tendsto (fun x : ℝ => 1 / (1 + Real.exp (2*(x-B)))) atTop (𝓝 0)
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hs

/-- Plane-wave normalization of the outgoing solution. -/
theorem rightJost_normalized_atTop {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) (B : ℝ) :
    Tendsto (fun x : ℝ => rightJost g B p x / Complex.exp (Complex.I*p*x))
      atTop (𝓝 1) := by
  have hw := Complex.continuous_ofReal.continuousAt.tendsto.comp (wallArgument_atTop B)
  have hl := (profile_spatial_continuousAt_zero hg hp).tendsto.comp (show
    Tendsto (fun x : ℝ => (wallArgument B x : ℂ)) atTop (𝓝 0) by simpa [Function.comp_def] using hw)
  simpa [rightJost,Complex.exp_ne_zero,profile_spatial_zero,Function.comp_def] using hl

theorem crest_slope_eq {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) (B : ℝ) :
    rightJostSlope g B p B = Complex.exp (Complex.I*p*B) *
      (Complex.I*p*profile g p (1/2) - crestDerivativeSeries g p/2) := by
  have hw : W B B = 1/2 := by simp [W,wallArgument]; norm_num
  have hs := terms_summable hg hp (w:=1/2) (by norm_num) 1
  have hm : moment 1 g p (1/2) = crestDerivativeSeries g p/2 := by
    unfold moment crestDerivativeSeries
    rw [hs.tsum_eq_zero_add]
    simp only [term, Nat.cast_zero, pow_one, zero_mul, zero_add, Nat.cast_succ]
    rw [← tsum_div_const]
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring
  simp only [rightJostSlope, M, E, H, hw, moment_zero, hm]
  ring

private def rev (B x : ℝ) := 2*B-x

private theorem reflect_deriv {f : ℝ → ℂ} {B x : ℝ} {d : ℂ}
    (hd : HasDerivAt f d (rev B x)) :
    HasDerivAt (fun y => f (rev B y)) (-d) x := by
  have hr : HasDerivAt (rev B) (-1) x := by
    change HasDerivAt (fun y : ℝ => 2*B-y) (-1) x
    simpa only [zero_sub, id_eq] using (hasDerivAt_const x (2*B)).fun_sub (hasDerivAt_id x)
  simpa only [Function.comp_def, neg_smul, one_smul] using hd.scomp x hr

private def spatialWronskian (g B : ℝ) (p : ℂ) (x : ℝ) :=
  rightJost g B p x * (-rightJostSlope g B p (rev B x)) -
    rightJostSlope g B p x * rightJost g B p (rev B x)

/-- The explicit crest constant equals the spatial Wronskian everywhere. -/
theorem wronskian_at_position {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (B x : ℝ) : rightJost g B p x * (-rightJostSlope g B p (2*B-x)) -
      rightJostSlope g B p x * rightJost g B p (2*B-x) = wronskian g B p := by
  have hd (y : ℝ) : HasDerivAt (spatialWronskian g B p) 0 y := by
    have hr := rightJost_hasDerivAt hg hp B y
    have hr' := rightJostSlope_hasDerivAt hg hp B y
    have hl := reflect_deriv (rightJost_hasDerivAt hg hp B (rev B y))
    have hl' := (reflect_deriv (rightJostSlope_hasDerivAt hg hp B (rev B y))).neg
    refine ((hr.mul hl').sub (hr'.mul hl)).congr_deriv ?_
    have hcosh : Real.cosh (rev B y-B) = Real.cosh (y-B) := by
      rw [show rev B y-B = -(y-B) by unfold rev; ring,Real.cosh_neg]
    rw [hcosh, Pi.neg_apply]
    ring
  have h := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) x B
  change spatialWronskian g B p x = wronskian g B p
  rw [h]
  simp only [spatialWronskian,rev,show 2*B-B=B by ring,wronskian,crest_slope_eq hg hp B]
  ring

private def numeratorSlope (g B : ℝ) (p : ℂ) (x : ℝ) : ℂ :=
  rightJost g B p 0 * (-rightJostSlope g B p (rev B x)) -
    rightJost g B p (2*B) * rightJostSlope g B p x

private theorem num_deriv {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) (B x : ℝ) :
    HasDerivAt (dirichletNumerator g B p) (numeratorSlope g B p x) x :=
  ((reflect_deriv (rightJost_hasDerivAt hg hp B (rev B x))).const_mul _).sub
    ((rightJost_hasDerivAt hg hp B x).const_mul _)

/-- The normalized two-solution expression is regular at the wall and obeys
the Schrödinger ODE throughout the line wherever the two solutions are independent. -/
theorem regularValue_spatial_IVP {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (B : ℝ) (hW : wronskian g B p ≠ 0) :
    regularValue g B p 0 = 0 ∧ HasDerivAt (regularValue g B p) 1 0 ∧
    ∃ v : ℝ → ℂ, ∀ x : ℝ, HasDerivAt (regularValue g B p) (v x) x ∧
      HasDerivAt v (((g / Real.cosh (x-B)^2 : ℝ) - p^2) * regularValue g B p x) x := by
  have d (x : ℝ) := (num_deriv hg hp B x).div_const (wronskian g B p)
  refine ⟨?_, ?_, fun y => numeratorSlope g B p y / wronskian g B p, fun x => ⟨d x, ?_⟩⟩
  · simp [regularValue,dirichletNumerator,mul_comm]
  · refine (d 0).congr_deriv ?_
    have h := wronskian_at_position hg hp B 0
    simp only [sub_zero] at h
    rw [numeratorSlope,rev,sub_zero,mul_comm (rightJost g B p (2*B)),h,div_self hW]
  · have hl := (reflect_deriv (rightJostSlope_hasDerivAt hg hp B (rev B x))).neg
    have hr := rightJostSlope_hasDerivAt hg hp B x
    refine (((hl.const_mul _).sub (hr.const_mul _)).div_const (wronskian g B p)).congr_deriv ?_
    have hcosh : Real.cosh (rev B x-B) = Real.cosh (x-B) := by
      rw [show rev B x-B = -(x-B) by unfold rev; ring,Real.cosh_neg]
    rw [hcosh]
    unfold regularValue dirichletNumerator rev
    ring

end ABCFormal.PoschlSeries
