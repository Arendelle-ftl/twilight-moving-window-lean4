import ABCFormal.RobinPreparation
import ABCFormal.CapGroundExist

/-! The capped preparations in the Pöschl–Teller twilight limit exist for all
sufficiently large heights and have a common explicitly bounded energy. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Real MeasureTheory Filter
open scoped Topology
open ABCFormal.PoschlTeller ABCFormal.CapShooting

theorem exists_capped_preparation {c : ℝ} (hc : 0<c) :
    ∃ eig : ℝ→ℝ, ∃ ψ dψ : ℝ→ℝ→ℝ, ∀ᶠ q : ℝ in atTop,
      CappedPreparation q (log (c*q)) (eig q) (energyUpper c) (ψ q) (dψ q) ∧
      (∫ x in Ioi (0:ℝ), (dψ q x)^2) +
      (∫ x in Ioi (0:ℝ), cappedPotential q (log (c*q)) x*(ψ q x)^2)=eig q := by
  classical
  let P := fun (q : ℝ) (Y : ℝ×(ℝ→ℝ)×(ℝ→ℝ)) =>
    CappedPreparation q (log (c*q)) Y.1 (energyUpper c) Y.2.1 Y.2.2 ∧
    (∫ x in Ioi (0:ℝ), (Y.2.2 x)^2)+(∫ x in Ioi (0:ℝ), cappedPotential q (log (c*q)) x*(Y.2.1 x)^2)=Y.1
  have h : ∀ᶠ q : ℝ in atTop, ∃ Y, P q Y := by
    have hb := (Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop hc tendsto_id)).eventually_gt_atTop 0
    have hq2 := (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0) :
      Tendsto (fun q:ℝ => q^2) atTop atTop).eventually_gt_atTop (energyUpper c)
    filter_upwards [cavity_robin_ground hc,hb,hq2] with q hG hB hq
    change 0<log (c*q) at hB
    obtain ⟨eig,he,u,v,hw,_,hode,hpos,hR⟩ := hG
    obtain ⟨N,_,hN,hE⟩ := normalized_capped_of_robin hB he.1 he.2.le (he.2.trans hq)
      (fun x => (hode x).1) (fun x => (hode x).2) hw hpos
      (show v _ = -sqrt (q^2-eig)*u _ by linarith only [hR])
    exact ⟨(eig,fun x => N*u x,fun x => N*v x),hN,hE⟩
  let X := fun q => Classical.epsilon (P q)
  exact ⟨fun q => (X q).1,fun q => (X q).2.1,fun q => (X q).2.2,
    h.mono fun q hq => Classical.epsilon_spec hq⟩

end ABCFormal.PoschlSeries
