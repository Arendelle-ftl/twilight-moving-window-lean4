import ABCFormal.PoschlTurning

/-! Capped-state comparison of the actual allowed and crest-inclusive
observations, given the rates of the lowest pole and its projected residues. -/
noncomputable section
open Real Filter
open scoped Topology
namespace ABCFormal.PoschlSeries
open ABCFormal.PoschlTeller

theorem capped_allowed_cut_action {c E : ℝ} {eig : ℝ → ℝ} {ψ dψ : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hE : 0 ≤ E)
    (h : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q)) :
    Tendsto (fun q : ℝ => log (cappedCutNorm q (log (c*q))
      (allowedEdge q (log (c*q)) (eig q)) (ψ q))/(π*q)) atTop (𝓝 (-2)) := by
  have hB : Tendsto (fun q : ℝ => log (c*q)) atTop atTop := tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  apply capped_inner_cut_action hc hE h (show 0<1/(1+E) by positivity)
  filter_upwards [h,eventually_ge_atTop (max 4 (E+4)),hB.eventually_ge_atTop (preparationRadius c E)] with q hh hq hb
  exact capped_allowed_edge_bounds hc hq hb hh

private theorem envelope_of_cut_cost {κ : ℝ} {a γ d : ℝ → ℝ} (hκ : κ < 0)
    (ha : ∀ᶠ q in atTop, 0 < a q)
    (hra : Tendsto (fun q : ℝ => log (a q)/(π*q)) atTop (𝓝 0))
    (hwidth : Tendsto (fun q : ℝ => log (1/γ q)/(π*q)) atTop (𝓝 2))
    (hd : Tendsto (fun q : ℝ => log (d q)/(π*q)) atTop (𝓝 κ)) :
    Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (a q) (d q) (γ q))/(π*q))
      atTop (𝓝 (2*(-κ)+3*2)) := by
  apply Action.coefficient_of_two_actions (tendsto_id.const_mul_atTop Real.pi_pos) (by linarith) _ hwidth
  have hh := hra.sub hd
  rw [zero_sub] at hh
  apply hh.congr'
  filter_upwards [ha,hd.eventually (gt_mem_nhds hκ)] with q hq hneg
  have hn : d q ≠ 0 := by
    intro hz
    simp only [hz,Real.log_zero,zero_div,lt_self_iff_false] at hneg
  rw [Real.log_div hq.ne' hn]
  simp only [id_eq]
  ring

/-- Both observables use the same capped mode and decay width. The two
residues may differ; each is required to have subexponential weight. -/
theorem capped_window_twilight_limits {c E : ℝ} {eig γ aAllowed aCrest : ℝ → ℝ} {ψ dψ : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hE : 0 ≤ E)
    (h : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q))
    (ha : ∀ᶠ q in atTop, 0 < aAllowed q ∧ 0 < aCrest q)
    (hrA : Tendsto (fun q : ℝ => log (aAllowed q)/(π*q)) atTop (𝓝 0))
    (hrC : Tendsto (fun q : ℝ => log (aCrest q)/(π*q)) atTop (𝓝 0))
    (hwidth : Tendsto (fun q : ℝ => log (1/γ q)/(π*q)) atTop (𝓝 2)) :
    (Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (aAllowed q)
      (cappedCutNorm q (log (c*q)) (allowedEdge q (log (c*q)) (eig q)) (ψ q)) (γ q))/(π*q)) atTop (𝓝 10))
    ∧ Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (aCrest q)
      (cappedCutNorm q (log (c*q)) (log (c*q)) (ψ q)) (γ q))/(π*q)) atTop (𝓝 9) := by
  constructor
  · convert envelope_of_cut_cost (by norm_num : -(2:ℝ)<0) (ha.mono fun q hq => hq.1)
      hrA hwidth (capped_allowed_cut_action hc hE h) using 2
    norm_num
  · convert envelope_of_cut_cost (by norm_num : -(3:ℝ)/2<0) (ha.mono fun q hq => hq.2)
      hrC hwidth (capped_crest_cut_action hc hE h) using 2
    norm_num

end ABCFormal.PoschlSeries
