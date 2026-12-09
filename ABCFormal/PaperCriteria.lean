import ABCFormal.WholeCriteria
import ABCFormal.OrthogonalPreparation

/-! Existence of the Bochner integrals at every admissible time, and the
finite-parameter characterization of the physical late root, including the
tangent and subcritical cases. -/

noncomputable section
namespace ABCFormal.PaperCriteria
open Filter Set MeasureTheory Real
open scoped Topology Interval ENNReal

theorem whole_ray_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ → E} {t₀ t δ : ℝ} (hδ : 0 < δ) (ht : t₀ ≤ t)
    (hc : ContinuousOn b (Icc 0 δ))
    (hi : IntegrableOn (weightedCut b t₀) (Ioi δ)) :
    IntegrableOn (weightedCut b t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hδ.le, integrableOn_union]
  have hw : Continuous (fun y : ℝ => exp (-(t*y)) * sqrt y) := by fun_prop
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp
    ((hw.continuousOn.smul hc).intervalIntegrable_of_Icc hδ.le), ?_⟩
  let m := fun y : ℝ => exp (-((t-t₀)*y))
  have hmc : Continuous m := by dsimp [m]; fun_prop
  have hm : MemLp m ∞ (volume.restrict (Ioi δ)) := by
    apply memLp_top_of_bound hmc.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr ht) (hδ.trans hy).le))
  apply (hi.smul_of_top_right hm).congr
  apply Eventually.of_forall
  intro y
  change m y • weightedCut b t₀ y = weightedCut b t y
  unfold m weightedCut
  rw [smul_smul, ← mul_assoc, ← Real.exp_add]
  congr 3
  ring

/-- The weighted mean locating the sign change of the explicit
zero-overlap preparation lies strictly inside the well. -/
theorem overlap_barycenter_mem {v : ℝ → ℝ} (hc : ContinuousOn v (Icc 0 1))
    (hp : ∀ x ∈ Ioo 0 1, 0 < v x) :
    let w := fun x : ℝ => v x * (x*(1-x))
    (∫ x in (0:ℝ)..1, x*w x) / (∫ x in (0:ℝ)..1, w x) ∈ Ioo (0:ℝ) 1 := by
  let w := fun x : ℝ => v x * (x*(1-x))
  have hw : ContinuousOn w (Icc 0 1) :=
    hc.mul (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  have hpos (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 < w x :=
    mul_pos (hp x hx) (mul_pos hx.1 (sub_pos.mpr hx.2))
  have hi := hw.intervalIntegrable_of_Icc zero_le_one (μ := volume)
  have hxi := (continuousOn_id.mul hw).intervalIntegrable_of_Icc zero_le_one (μ := volume)
  have hD := intervalIntegral.intervalIntegral_pos_of_pos_on hi hpos zero_lt_one
  have hN := intervalIntegral.intervalIntegral_pos_of_pos_on hxi
    (fun x hx => mul_pos hx.1 (hpos x hx)) zero_lt_one
  have hgap := intervalIntegral.intervalIntegral_pos_of_pos_on (hi.sub hxi)
    (fun x hx => show 0 < w x - x*w x by
      simpa only [sub_mul, one_mul] using mul_pos (sub_pos.mpr hx.2) (hpos x hx)) zero_lt_one
  rw [intervalIntegral.integral_sub hi hxi] at hgap
  exact ⟨div_pos hN hD, (div_lt_one hD).2 (sub_pos.mp hgap)⟩

open Action in
theorem late_envelope_iff {a d γ x : ℝ} (ha : 0 < a) (hd : 0 < d) (hγ : 0 < γ) :
    (3 < x ∧ a * exp (-x/2) = d * (γ/x)^(3/2:ℝ)) ↔
      balance 3 < balanceData a d γ ∧ x = lateRoot (balanceData a d γ) := by
  constructor
  · rintro ⟨hx, he⟩
    have hbal := (envelope_iff ha hd hγ (by linarith : 0 < x)).mp he
    have hD : balance 3 < balanceData a d γ := hbal ▸
      balance_strictMonoOn (le_refl (3:ℝ)) hx.le hx
    obtain ⟨hy, hf⟩ := lateRoot_spec hD
    exact ⟨hD, balance_strictMonoOn.injOn hx.le hy.le (hbal.trans hf.symm)⟩
  · rintro ⟨hD, rfl⟩
    obtain ⟨hx, he⟩ := lateRoot_spec hD
    exact ⟨hx, (envelope_iff ha hd hγ (by linarith)).mpr he⟩

end ABCFormal.PaperCriteria
