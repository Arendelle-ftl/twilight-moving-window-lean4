import ABCFormal.ProfileWellSource

/-! The pole coefficient for arbitrary integrable source in the well agrees
with the projection of the ordered outgoing Green kernel. -/
noncomputable section
namespace ABCFormal.ProfileWellSource
open Complex Filter Set MeasureTheory ProfileBox
open scoped Topology Interval
def green (a x : ℝ) (ψ : ℝ→ℂ) (F H : ℂ→ℂ) (p : ℂ) := (∫ y : ℝ in (0:ℝ)..a,
  mode p (min x y)*(F p*Complex.cos (p*(max x y:ℝ))+H p*mode p (max x y))*ψ y)/F p

private theorem continuous_mode_at (x : ℝ) : Continuous (fun k : ℂ => mode k x) := by
  have hp : Continuous (fun k : ℂ => (k, x)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using! mode_joint.comp hp

set_option maxHeartbeats 1000000 in
theorem green_residue {a : ℝ} (ha : 0≤a) {ψ : ℝ→ℂ} (hψ : IntervalIntegrable ψ volume 0 a)
    (x : ℝ) {p : ℂ} {F H : ℂ→ℂ} (hz : F p=0) (hd : deriv F p≠0) (hH : ContinuousAt H p) :
    Tendsto (fun k => (p^2-k^2)*green a x ψ F H k) (𝓝[≠] p)
      (𝓝 (factor p (H p) (deriv F p)*mode p x*transform a ψ p)) := by
  let f := fun t : ℂ × ℝ => mode t.1 (min x t.2)*Complex.cos (t.1*(max x t.2:ℝ))
  have hf : Continuous f := by
    apply Continuous.mul (mode_joint.comp (continuous_fst.prodMk (continuous_const.min continuous_snd)))
    fun_prop
  let R := fun k : ℂ => ∫ y in (0:ℝ)..a, f (k,y)*ψ y
  have hR : Continuous R := projection_cont ha hf hψ
  have he (k : ℂ) : green a x ψ F H k =
      (F k*R k + H k*mode k x*transform a ψ k)/F k := by
    have hsplit (y : ℝ) : mode k (min x y) *
        (F k*Complex.cos (k*(max x y:ℝ))+H k*mode k (max x y))*ψ y =
        F k*(f (k,y)*ψ y)+(H k*mode k x)*(mode k y*ψ y) := by
      have hm : mode k (min x y)*mode k (max x y) = mode k x*mode k y := by
        rcases le_total x y with h|h <;> simp [h,mul_comm]
      dsimp only [f]
      linear_combination (H k*ψ y)*hm
    have hfi : IntervalIntegrable (fun y => f (k,y)*ψ y) volume 0 a := hψ.continuousOn_mul ((hf.comp (continuous_const.prodMk continuous_id)).continuousOn (s:=uIcc 0 a))
    have hgi : IntervalIntegrable (fun y => mode k y*ψ y) volume 0 a := hψ.continuousOn_mul ((mode_joint.comp (continuous_const.prodMk continuous_id)).continuousOn (s:=uIcc 0 a))
    simp only [green,hsplit,intervalIntegral.integral_add (hfi.const_mul _) (hgi.const_mul _),
      intervalIntegral.integral_const_mul]; rfl
  simp_rw [he]
  have hm := continuous_mode_at x
  have hF := differentiableAt_of_deriv_ne_zero hd
  let N := fun k => F k * R k + H k * mode k x * transform a ψ k
  have hN : ContinuousAt N p := by
    simpa only [N, Pi.add_def, Pi.mul_def] using!
      (hF.continuousAt.mul hR.continuousAt).add
        ((hH.mul hm.continuousAt).mul (transform_cont ha hψ).continuousAt)
  have hlim : -(2*p)*N p / deriv F p =
      factor p (H p) (deriv F p)*mode p x*transform a ψ p := by
    simp only [N, factor, hz, zero_mul, zero_add]
    ring
  rw [← hlim]
  exact energy_residue hF hz hd hN
end ABCFormal.ProfileWellSource
