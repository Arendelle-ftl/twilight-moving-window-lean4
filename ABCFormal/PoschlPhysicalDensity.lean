import ABCFormal.PoschlFullFourier
import ABCFormal.PoschlHighProjection
import ABCFormal.PoschlTransfer

/-! For every positive energy, the outgoing-sheet density used in the
unwindowed Fourier transform equals the double spatial projection of the
jump of the canonical Dirichlet Green kernel. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex MeasureTheory
open scoped Topology Interval

def canonicalGreen (g B : ℝ) (p : ℂ) (x y : ℝ) : ℂ :=
  (jostTransfer g B).s (p^2) (min x y)*rightJost g B p (max x y)/rightJost g B p 0

private theorem transfer_pair {g : ℝ} (hg : 0≤g) (B x : ℝ) {p : ℂ} (hp : |p.im|<1/2) (hp0 : p≠0) :
    rightJost g B (-p) 0 * rightJost g B p x - rightJost g B p 0 * rightJost g B (-p) x =
      (2*I*p)*(jostTransfer g B).s (p^2) x := by
  have h := pairRegular_eq_transfer hg B x hp hp0
  unfold pairRegular at h
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hp0)] at h
  rw [h,mul_comm]

theorem canonical_green_jump {g : ℝ} (hg : 0≤g) (B x y : ℝ) {p : ℂ}
    (hp : |p.im|<1/2) (hp0 : p≠0) (hj : rightJost g B p 0≠0) (hm : rightJost g B (-p) 0≠0) :
    canonicalGreen g B p x y - canonicalGreen g B (-p) x y =
      (2*I*p) * ((jostTransfer g B).s (p^2) x*(jostTransfer g B).s (p^2) y) /
       (rightJost g B p 0*rightJost g B (-p) 0) := by
  unfold canonicalGreen
  rw [neg_sq]
  have hh := transfer_pair hg B (max x y) hp hp0
  field_simp [hj,hm]
  rcases le_total x y with hy|hx
  · simp only [min_eq_left hy,max_eq_right hy] at *
    linear_combination (jostTransfer g B).s (p^2) x * hh
  · simp only [min_eq_right hx,max_eq_left hx] at *
    linear_combination (jostTransfer g B).s (p^2) y * hh

end ABCFormal.PoschlSeries
