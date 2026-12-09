import ABCFormal.Action

/-! Arbitrary families need not have the same width and threshold action.
This theorem characterizes the exact condition on the *effective* threshold
action, including the prepared source and the detector, with subexponential
prefactors. It does not require the ratio of the actions to have a limit. -/
noncomputable section
namespace ABCFormal.ProfileUniversality
open Filter Real Action
open scoped Topology

set_option maxHeartbeats 600000 in
theorem action_matching_iff {ι : Type*} {l : Filter ι}
    {S T γ a d w p : ι→ℝ} (hS : Tendsto S l atTop)
    (hpos : ∀ᶠ i in l, 0<γ i ∧ 0<a i ∧ 0<d i ∧ 0<w i ∧ 0<p i)
    (hw : ∀ᶠ i in l, γ i = w i*exp (-(2*S i)))
    (ht : ∀ᶠ i in l, d i/a i = p i*exp (-(2*T i)))
    (hsw : Tendsto (fun i => log (w i)/S i) l (𝓝 0))
    (hst : Tendsto (fun i => log (p i)/S i) l (𝓝 0)) :
    let X := fun i => lateRoot (balanceData (a i) (d i) (γ i))
    (Tendsto (fun i => X i/S i) l (𝓝 10) ↔ Tendsto (fun i => T i/S i) l (𝓝 1)) ∧
    ∀ r : ℝ, 0≤r → Tendsto (fun i => T i/S i) l (𝓝 r) →
      Tendsto (fun i => X i/S i) l (𝓝 (6+4*r)) := by
  have same : Tendsto (fun i => S i/S i) l (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hS.eventually_gt_atTop 0] with i hi
    exact (div_self hi.ne').symm
  have W := product_action (v:=γ) (P:=w) (T:=S) (S:=S) (r:=1) ((hpos.and hw).mono fun i h => ⟨h.1.2.2.2.1,by simpa only [neg_mul] using h.2⟩) hsw same
  rw [mul_one] at W
  have ht' (r : ℝ) (h : Tendsto (fun i => T i/S i) l (𝓝 r)) :
      Tendsto (fun i => log (a i/d i)/S i) l (𝓝 (2*r)) := by
    have H := product_action (v:=fun i => d i/a i) (P:=p) (T:=T) (S:=S) (r:=r) ((hpos.and ht).mono fun i h => ⟨h.1.2.2.2.2,by simpa only [neg_mul] using h.2⟩) hst h
    simpa only [one_div,inv_div] using H
  dsimp only
  constructor
  · rw [coefficient_ten_iff hS W]
    constructor
    · intro h
      have H := (h.add hst).div_const 2
      norm_num at H
      apply H.congr'
      filter_upwards [hpos,ht] with i hp he
      have h' : a i/d i = (p i * exp (-(2*T i)))⁻¹ := by rw [← he,inv_div]
      rw [h',log_inv,log_mul hp.2.2.2.2.ne' (exp_pos _).ne',log_exp]
      ring
    · intro h
      simpa using ht' 1 h
  · intro r hr h
    have H := coefficient_of_two_actions hS (by positivity : 0<2*(2*r)+3*2) (ht' r h) W
    rwa [show 2*(2*r)+3*2=6+4*r by ring] at H
end ABCFormal.ProfileUniversality
