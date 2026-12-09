import ABCFormal.PoschlGreen
import ABCFormal.PoschlFourier

/-! Canonical regular wave at nonzero momentum. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex
open scoped Topology

/-- Canonical regular solution from Jost waves at opposite momentum.
No reflected-crest Wronskian occurs in this representation. -/
def pairRegular (g B : ℝ) (p : ℂ) (x : ℝ) :=
  (rightJost g B (-p) 0 * rightJost g B p x - rightJost g B p 0 * rightJost g B (-p) x) /
    (2*I*p)

theorem pairRegular_at_wall (g B : ℝ) (p : ℂ) : pairRegular g B p 0 = 0 := by
  simp [pairRegular,mul_comm]

theorem pairRegular_hasDerivAt_wall {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (hp0 : p ≠ 0) (B : ℝ) : HasDerivAt (pairRegular g B p) 1 0 := by
  have H := (((rightJost_hasDerivAt hg hp B 0).const_mul (rightJost g B (-p) 0)).sub
    ((rightJost_hasDerivAt hg (p:=-p) (by simpa using hp) B 0).const_mul (rightJost g B p 0))).div_const (2*I*p)
  refine H.congr_deriv ?_
  rw [mul_comm (rightJost g B p 0),opposite_jost_W hg hp B 0,
    div_self (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hp0)]

theorem pole_spatial_slope_ne {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (hp0 : p ≠ 0) (B : ℝ) (hz : rightJost g B p 0 = 0) : rightJostSlope g B p 0 ≠ 0 := by
  intro h
  have H := opposite_jost_W hg hp B 0
  rw [hz,h,mul_zero,mul_zero,sub_zero] at H
  exact (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hp0) H.symm

theorem pairRegular_at_pole {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (hp0 : p ≠ 0) (B : ℝ) (hz : rightJost g B p 0 = 0) (x : ℝ) :
    rightJost g B p x = rightJostSlope g B p 0 * pairRegular g B p x := by
  have H := opposite_jost_W hg hp B 0
  rw [hz,mul_zero,sub_zero] at H
  rw [pairRegular,hz,zero_mul,sub_zero]
  have hden := mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) I_ne_zero) hp0
  field_simp
  linear_combination -(rightJost g B p x) * H

theorem pairRegular_continuousAt {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ < 1/2)
    (hp0 : p ≠ 0) (B x : ℝ) : ContinuousAt (fun k => pairRegular g B k x) p := by
  have hplus (x : ℝ) := (rightJost_analytic_at hg B x hp).continuousAt
  have hminus (x : ℝ) := ((rightJost_analytic_at hg B x (p:=-p) (by simpa using hp)).continuousAt.comp continuous_neg.continuousAt)
  exact (((hminus 0).mul (hplus x)).sub ((hplus 0).mul (hminus x))).div
    (continuousAt_const.mul continuousAt_id) (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hp0)

/-- Spatial IVP of the two-sheet regular solution throughout the disk away
from the branching point, including the Dirichlet poles. -/
theorem pairRegular_spatial_IVP {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (hp0 : p ≠ 0) (B : ℝ) : ∃ v : ℝ → ℂ, pairRegular g B p 0 = 0 ∧ v 0 = 1 ∧
    ∀ x, HasDerivAt (pairRegular g B p) (v x) x ∧
      HasDerivAt v (((g/Real.cosh (x-B)^2 : ℝ) - p^2)*pairRegular g B p x) x := by
  let d := 2*I*p
  let v := fun x => (rightJost g B (-p) 0 * rightJostSlope g B p x -
    rightJost g B p 0 * rightJostSlope g B (-p) x)/d
  have hm : ‖-p‖ ≤ 1/2 := by simpa using hp
  have h1 (x : ℝ) : HasDerivAt (pairRegular g B p) (v x) x :=
    (((rightJost_hasDerivAt hg hp B x).const_mul _).sub ((rightJost_hasDerivAt hg hm B x).const_mul _)).div_const _
  refine ⟨v,pairRegular_at_wall _ _ _,(h1 0).unique (pairRegular_hasDerivAt_wall hg hp hp0 B),fun x => ⟨h1 x,?_⟩⟩
  refine ((((rightJostSlope_hasDerivAt hg hp B x).const_mul _).sub
    ((rightJostSlope_hasDerivAt hg hm B x).const_mul _)).div_const _).congr_deriv ?_
  unfold pairRegular
  dsimp only [d]
  ring

end ABCFormal.PoschlSeries
