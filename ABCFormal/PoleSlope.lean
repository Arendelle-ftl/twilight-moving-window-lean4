import ABCFormal.Action
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Real-energy flux and Taylor control at a narrow complex Dirichlet zero.
In this lemma S denotes the barrier action. The norm of the spatial derivative
of the outgoing solution and the norm of the momentum derivative of the wall
determinant have the same exponential cost. -/
noncomputable section
namespace ABCFormal.PoleSlope
open Filter Set Real
open scoped Topology

theorem flux_taylor_bounds {δ U f dr d k m : ℝ}
    (hδ : 0<δ) (hU : 0<U) (hf : 0≤f) (hdr : 0≤dr)
    (hsmall : (δ*U)^2≤m/2) (hflux : m≤f*dr) (hdrU : dr≤U)
    (hfU : f≤δ*U) (hd : dr≤d+δ*U) (htay : f≤δ*k+δ^2*U) :
    m/(2*(δ*U))≤d ∧ m/(2*(δ*U))≤k := by
  have ha := mul_le_mul_of_nonneg_left hd (mul_nonneg hδ.le hU.le)
  have hb := (mul_le_mul_of_nonneg_right hfU hdr).trans ha
  have hd' := hflux.trans hb
  have hfa := (mul_le_mul_of_nonneg_left hdrU hf).trans (mul_le_mul_of_nonneg_right htay hU.le)
  have hk' := hflux.trans hfa
  constructor <;> rw [div_le_iff₀ (by positivity)] <;> nlinarith only [hd',hk',hsmall]

set_option maxHeartbeats 650000 in
theorem derivative_actions {ι : Type*} {l : Filter ι} {S δ U f dr d k : ι → ℝ} {m : ℝ}
    (hm : 0<m) (hS : Tendsto S l atTop)
    (hδ : Tendsto (fun i => log (δ i)/S i) l (𝓝 (-2)))
    (hU : Tendsto (fun i => log (U i)/S i) l (𝓝 1))
    (hp : ∀ᶠ i in l, 0<δ i ∧ 0<U i ∧ 0≤f i ∧ 0≤dr i ∧ m≤f i*dr i ∧
      dr i≤U i ∧ f i≤δ i*U i ∧ dr i≤d i+δ i*U i ∧
      f i≤δ i*k i+(δ i)^2*U i ∧ d i≤U i ∧ k i≤U i) :
    Tendsto (fun i => log (d i)/S i) l (𝓝 1) ∧
    Tendsto (fun i => log (k i)/S i) l (𝓝 1) ∧
    (∀ᶠ i in l, 0<d i ∧ 0<k i) := by
  have hProd : Tendsto (fun i => log (δ i*U i)/S i) l (𝓝 (-1)) := by
    have H := hδ.add hU
    norm_num at H
    apply H.congr'
    filter_upwards [hp] with i hi
    rw [log_mul hi.1.ne' hi.2.1.ne',add_div]
  have hNeg : Tendsto (fun i => -log (δ i*U i)) l atTop := by
    have H : Tendsto (fun i => -(log (δ i*U i)/S i)) l (𝓝 1) := by simpa using hProd.neg
    apply (Tendsto.pos_mul_atTop (by norm_num : 0<(1:ℝ)) H hS).congr'
    filter_upwards [hS.eventually_gt_atTop 0] with i h
    rw [← neg_div,div_mul_cancel₀ _ h.ne']
  have hSmall : Tendsto (fun i => δ i*U i) l (𝓝 0) := by
    have H := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hNeg)
    apply H.congr'
    filter_upwards [hp] with i hi
    change Real.exp (- -Real.log (δ i*U i)) = δ i*U i
    rw [neg_neg, Real.exp_log (mul_pos hi.1 hi.2.1)]
  have hs : ∀ᶠ i in l, (δ i*U i)^2≤m/2 := by
    have H := hSmall.pow 2
    rw [zero_pow (by decide : (2:ℕ)≠0)] at H
    exact (H.eventually_le_const (half_pos hm))
  have hb := hp.and hs
  have hb' : ∀ᶠ i in l, 0<δ i ∧ 0<U i ∧ m/(2*(δ i*U i))≤d i ∧
      m/(2*(δ i*U i))≤k i ∧ d i≤U i ∧ k i≤U i := by
    filter_upwards [hb] with i hi
    obtain ⟨⟨hd,hU',hf,hr,hflux,hrU,hfU,hdr,ht,hdu,hku⟩,hs'⟩ := hi
    obtain ⟨h1,h2⟩ := flux_taylor_bounds hd hU' hf hr hs' hflux hrU hfU hdr ht
    exact ⟨hd,hU',h1,h2,hdu,hku⟩
  have hL : Tendsto (fun i => log (m/(2*(δ i*U i)))/S i) l (𝓝 1) := by
    have H := ((tendsto_const_nhds (x:=log (m/2))).div_atTop hS).sub hProd
    norm_num at H
    apply H.congr'
    filter_upwards [hp] with i hi
    rw [show m/(2*(δ i*U i))=(m/2)/(δ i*U i) by ring,log_div (by positivity)
      (mul_pos hi.1 hi.2.1).ne', sub_div]
  have squeeze (v : ι → ℝ)
      (hv : ∀ᶠ i in l, 0<δ i ∧ 0<U i ∧ m/(2*(δ i*U i))≤v i ∧ v i≤U i) :
      Tendsto (fun i => log (v i)/S i) l (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
    · filter_upwards [hv,hS.eventually_gt_atTop 0] with i hi hiS
      exact div_le_div_of_nonneg_right (Real.log_le_log
        (div_pos hm (by have := hi.1; have := hi.2.1; positivity)) hi.2.2.1) hiS.le
    · filter_upwards [hv,hS.eventually_gt_atTop 0] with i hi hiS
      have hx := div_pos hm (show 0<2*(δ i*U i) by have := hi.1; have := hi.2.1; positivity)
      exact div_le_div_of_nonneg_right (Real.log_le_log (hx.trans_le hi.2.2.1) hi.2.2.2) hiS.le
  refine ⟨squeeze d (hb'.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1⟩)),
    squeeze k (hb'.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.2⟩)), ?_⟩
  filter_upwards [hb'] with i hi
  have hx := div_pos hm (show 0<2*(δ i*U i) by have := hi.1; have := hi.2.1; positivity)
  exact ⟨hx.trans_le hi.2.2.1,hx.trans_le hi.2.2.2.1⟩
end ABCFormal.PoleSlope
