import ABCFormal.ProfileCommon

/-! Nonrectangular example with two soft edges. With unit well and
barrier widths, U(x)=(x(1-x))² has optical length 1/6. -/
noncomputable section
namespace ABCFormal.ProfileSoftEdge
open Filter Set MeasureTheory ProfileModel
open scoped Topology Interval

def shape (x : ℝ) := (x*(1-x))^2
def model : Barrier := Barrier.ofProfile 1 1 shape zero_lt_one zero_lt_one
  (.smooth (by unfold shape; fun_prop)) (fun x _ => sq_nonneg _)
  (fun s t hs hst ht => intervalIntegral.intervalIntegral_pos_of_pos_on
    ((show Continuous shape by unfold shape; fun_prop).intervalIntegrable ..) (fun x hx =>
      sq_pos_of_pos (mul_pos (hs.trans_lt hx.1) (sub_pos.mpr (hx.2.trans_le ht)))) hst)

theorem length_eq : model.length=1/6 := by
  change (∫ x : ℝ in (0:ℝ)..1, Real.sqrt ((x*(1-x))^2))=1/6
  have h : (∫ x : ℝ in (0:ℝ)..1, Real.sqrt ((x*(1-x))^2))=∫ x : ℝ in (0:ℝ)..1, x-x^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    change Real.sqrt ((x*(1-x))^2) = x-x^2
    rw [Real.sqrt_sq (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
    ring
  rw [h]
  have hlin : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable ..
  have hsq : IntervalIntegrable (fun x : ℝ => x^2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable ..
  rw [intervalIntegral.integral_sub hlin hsq]
  norm_num [integral_id,integral_pow]

theorem twilight_per_height_parameter :
    ∃ P : ℝ→ℂ, ∃ k : ℝ→ℝ, model.GroundPole P ∧ model.CappedGround 1 k ∧
    ∀ J ∈ ({model.boxedSource,model.groundSource 1 k}:Set (ℝ→ℂ→ℂ)),
      Tendsto (fun q => model.twilight P J q/q) atTop (𝓝 (5/3:ℝ)) := by
  obtain ⟨P,k,hp,hk,_,hJ,_⟩ := model.common_twilight 1 zero_lt_one
  refine ⟨P,k,hp,hk,fun J hj => ?_⟩
  have h := ((hJ J hj).2.1).mul_const model.length
  rw [length_eq] at h
  norm_num at h
  apply h.congr
  intro q
  dsimp only [Barrier.action]
  rw [length_eq]
  ring
end ABCFormal.ProfileSoftEdge
