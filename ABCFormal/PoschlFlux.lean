import ABCFormal.PoschlGreen
import Twilight.ResonanceLocation

/-! Current identities for the actual outgoing Pöschl–Teller solution.
At an outgoing Dirichlet pole, its width is computed on any finite interval,
even when the exterior potential has a tail. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set MeasureTheory Twilight
open scoped Topology

theorem current_derivative {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (B x : ℝ) :
    HasDerivAt (fun r => spatialCurrent (rightJost g B p r) (rightJostSlope g B p r))
      (-(p^2).im * Complex.normSq (rightJost g B p x)) x := by
  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub]
    using hasDerivAt_spatialCurrent (rightJost_hasDerivAt hg hp B x)
      (rightJostSlope_hasDerivAt hg hp B x)

theorem dirichlet_pole_flux {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) (B R : ℝ)
    (hpole : rightJost g B p 0 = 0) :
    (-2*(p^2).im) * (∫ x in (0:ℝ)..R, Complex.normSq (rightJost g B p x)) =
      2*spatialCurrent (rightJost g B p R) (rightJostSlope g B p R) := by
  have hc : Continuous (rightJost g B p) := continuous_iff_continuousAt.mpr
    (fun x => (rightJost_hasDerivAt hg hp B x).continuousAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=R)
    (fun x _ => current_derivative hg hp B x)
    ((continuous_const.mul (Complex.continuous_normSq.comp hc)).intervalIntegrable 0 R)
  rw [intervalIntegral.integral_const_mul, hpole] at h
  simp only [spatialCurrent, star_zero, zero_mul, Complex.zero_im, sub_zero] at h
  unfold spatialCurrent
  linear_combination 2 * h

private theorem current_of_unit_phase (a b z : ℂ) (hz : Complex.normSq z = 1) :
    spatialCurrent (a*z) (b*z) = spatialCurrent a b := by
  have h : star z * z = 1 := by rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hz]; norm_num
  unfold spatialCurrent
  rw [star_mul]
  congr 1
  calc star z * star a * (b * z) = (star a * b) * (star z * z) := by ring
       _ = star a*b := by rw [h, mul_one]

/-- The normalization at infinity fixes the interior current at real energy. -/
theorem real_momentum_current {g p : ℝ} (hg : 0 ≤ g) (hp : ‖(p:ℂ)‖ ≤ 1/2) (B R : ℝ) :
    spatialCurrent (rightJost g B p R) (rightJostSlope g B p R) = p := by
  let j := fun r => spatialCurrent (rightJost g B p r) (rightJostSlope g B p r)
  have hd (r : ℝ) : HasDerivAt j 0 r := by
    simpa only [← Complex.ofReal_pow, Complex.ofReal_im, neg_zero, zero_mul, j]
      using current_derivative hg hp B r
  have he (r : ℝ) : j R = j r := is_const_of_deriv_eq_zero
    (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) R r
  have h1 := rightJost_normalized_atTop hg hp B
  have h2 := rightJostSlope_normalized_atTop hg hp B
  have h3 := Complex.continuous_im.continuousAt.tendsto.comp
    ((continuous_star.continuousAt.tendsto.comp h1).mul h2)
  have hgoal : Tendsto j atTop (𝓝 p) := by
    have hh : (star (1:ℂ) * (Complex.I*(p:ℂ))).im = p := by simp
    rw [hh] at h3
    apply h3.congr
    intro r
    let z := Complex.exp (Complex.I*(p:ℂ)*r)
    have hz : Complex.normSq z = 1 := by
      simp [z, Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    change spatialCurrent (rightJost g B p r / z) (rightJostSlope g B p r / z) = j r
    simpa [hz0,j] using
      (current_of_unit_phase (rightJost g B p r/z) (rightJostSlope g B p r/z) z hz).symm
  have hconst : Tendsto j atTop (𝓝 (j R)) := tendsto_const_nhds.congr he
  exact tendsto_nhds_unique hconst hgoal

end ABCFormal.PoschlSeries
