import ABCFormal.PoschlFullCapFourier
import ABCFormal.PoschlFullGreen

/-! Untruncated energy and spatial transforms of the outgoing Green jump
for the full half-line capped preparation. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex MeasureTheory ABCFormal.PoschlTeller
open scoped Topology

/-- The full half-line double pairing of the canonical Green jump with the
capped preparation has a nonzero leading survival-amplitude coefficient. -/
theorem fullCapFourier {q c eig E : ℝ} {ψ dψ : ℝ→ℝ}
    (hc : 0<c) (hq : max 6 (E+6)≤q) (hB : preparationRadius c E≤Real.log (c*q))
    (h : CappedPreparation q (Real.log (c*q)) eig E ψ dψ) :
    let g := q^2
    let B := Real.log (c*q)
    let C := fourierLead (fullSurvivalDensity g B ψ 0)
    C≠0 ∧ Tendsto (fun t : ℝ => t^(3/2:ℝ) • ∫ e : ℝ in Ioi 0,
      Complex.exp (-I*(e:ℂ)*t)*greenProjection g B ψ (Real.sqrt e:ℂ)) atTop (𝓝 C) := by
  let B := Real.log (c*q)
  have hB₀ : 0≤B := (show 0≤preparationRadius c E from zero_le_one.trans (le_max_left ..)).trans hB
  obtain ⟨K,hK,hdec⟩ := capped_exp4_bound hB₀ hq h
  have hi : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0) := by
    apply ((integrableOn_exp_neg_Ioi 0).const_mul K).mono'
      ((Real.continuous_exp.mul h.cont.norm).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    simp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    calc
      _ ≤ Real.exp x*(K*Real.exp (-(4*x))) := mul_le_mul_of_nonneg_left (hdec x hx.le) (Real.exp_pos _).le
      _ = K*Real.exp (-(3*x)) := by rw [mul_left_comm,←Real.exp_add];congr 2;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [show 0<x from hx])) hK
  obtain ⟨hn,ht⟩ := capped_survival_full_fourier hc hq hB h
  refine ⟨hn,ht.congr' (Eventually.of_forall fun t => ?_)⟩
  rw [fullFourier_eq_green (sq_nonneg q) B h.cont hi t]

end ABCFormal.PoschlSeries
