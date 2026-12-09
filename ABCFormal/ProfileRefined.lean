import ABCFormal.ProfileModel

/-! Refined late-time shift and direct logarithmic costs of both physical
coefficients. For a fixed profile a common normalization of the source
cancels before taking logarithms. -/
noncomputable section
namespace ABCFormal.ProfileBalance
open Filter Real
open scoped Topology

theorem rate_refinement {ι : Type*} {l : Filter ι} {a d γ : ι→ℝ} {r : ℝ}
    (hr : 0<r) (ht : Tendsto (fun i => log (1/γ i)) l atTop)
    (hg : ∀ᶠ i in l, 0<γ i) (h : Tendsto (fun i => γ i*(a i/d i)) l (𝓝 r)) :
    Tendsto (fun i => Action.lateRoot (Action.balanceData (a i) (d i) (γ i)) -
      5*log (1/γ i)-3*log (log (1/γ i))) l (𝓝 (2*log r + 3*log 5)) := by
  let Y := fun i => log (1/γ i)
  let D := fun i => Action.balanceData (a i) (d i) (γ i)
  have hlog := (continuousAt_log hr.ne').tendsto.comp h
  have hshift : Tendsto (fun i => D i-5*Y i) l (𝓝 (2*log r)) := by
    apply (hlog.const_mul 2).congr'
    filter_upwards [hg,h.eventually (lt_mem_nhds hr)] with i hi hpos
    have hquot := (mul_pos_iff_of_pos_left hi).mp hpos
    dsimp [D,Y,Action.balanceData]
    rw [log_mul hi.ne' hquot.ne',log_div one_ne_zero hi.ne',log_one]
    ring
  have hratio : Tendsto (fun i => D i/Y i) l (𝓝 5) := by
    have hh := (hshift.div_atTop ht).add_const 5
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [ht.eventually_gt_atTop 0] with i hp
    change 0<Y i at hp
    change (D i-5*Y i)/Y i+5 = D i/Y i
    field_simp [hp.ne']; ring
  have hD : Tendsto D l atTop := by
    apply (hRatioMul hratio ht).congr' _ 
    filter_upwards [ht.eventually_gt_atTop 0] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have hlogdiff : Tendsto (fun i => log (D i)-log (Y i)) l (𝓝 (log 5)) := by
    apply ((continuousAt_log (by norm_num : (5:ℝ)≠0)).tendsto.comp hratio).congr'
    filter_upwards [hD.eventually_gt_atTop 0,ht.eventually_gt_atTop 0] with i hD hY
    exact log_div hD.ne' hY.ne'
  have hh := ((Action.lateRoot_refined.comp hD).add hshift).add (hlogdiff.const_mul 3)
  rw [zero_add] at hh
  apply hh.congr
  intro i
  dsimp only [Function.comp_apply,D,Y]
  ring
where hRatioMul {D Y : ι→ℝ} (h : Tendsto (fun i => D i/Y i) l (𝓝 5)) (ht : Tendsto Y l atTop) :
    Tendsto (fun i => (D i/Y i)*Y i) l atTop := Tendsto.pos_mul_atTop (by norm_num) h ht
end ABCFormal.ProfileBalance

namespace ABCFormal.ProfileModel.Barrier
open ProfileBox Filter Set Real
open scoped Topology
variable (B : Barrier)

theorem log_width {P : ℝ→ℂ} (hP : B.GroundPole P) :
    Tendsto (fun q => log (1/Gamma P q)/B.action q) atTop (𝓝 2) := by
  have ha := B.well_pos
  have hf := freq_pos ha
  have hw : 0<4*freq B.a^3/B.a := by positivity
  apply ProfileBalance.scaled_log (one_div_pos.mpr hw) B.action_top (B.K_top.eventually_gt_atTop 0)
    B.log_transfer
  simpa [one_div,div_eq_mul_inv,mul_inv_rev] using hP.width.inv₀ hw.ne'

theorem source_log_costs {P : ℝ→ℂ} (hP : B.GroundPole P) (J : ℝ→ℂ→ℂ) {j : ℝ} (hj : 0<j)
    (hJ : Tendsto (fun q => ‖J q (P q)‖/‖J q 0‖) atTop (𝓝 j)) :
    Tendsto (fun q => log (B.poleNorm P J q/B.tailNorm J q)/B.action q) atTop (𝓝 2) ∧
    Tendsto (fun q => log (1/Gamma P q)/B.action q) atTop (𝓝 2) :=
  ⟨(Action.coefficient_ten_iff B.action_top (B.log_width hP)).1
    (B.source_twilight hP J hj hJ).2.1,B.log_width hP⟩

def shiftRatio (j : ℝ) := (4*(freq B.a)^3/B.a)*(scale B.a*j*B.a^2/B.endpointWeight)

theorem source_refinement {P : ℝ→ℂ} (hP : B.GroundPole P) (J : ℝ→ℂ→ℂ) {j : ℝ} (hj : 0<j)
    (hJ : Tendsto (fun q => ‖J q (P q)‖/‖J q 0‖) atTop (𝓝 j)) :
    Tendsto (fun q => B.twilight P J q - 5*log (1/Gamma P q)-3*log (log (1/Gamma P q)))
      atTop (𝓝 (2*log (B.shiftRatio j) + 3*log 5)) := by
  have ha := B.well_pos
  have hf := freq_pos ha
  have hw : 0<4*freq B.a^3/B.a := by positivity
  have hs := scale_pos ha
  have ht : 0<B.endpointWeight := div_pos (size_zero_pos ha)
    (mul_pos (by norm_num) (sqrt_pos.mpr pi_pos))
  have hpos : 0<B.shiftRatio j := by unfold shiftRatio; positivity
  have hG : ∀ᶠ q in atTop, 0<Gamma P q := by
    filter_upwards [hP.width.eventually (lt_mem_nhds hw)] with q hq
    exact pos_of_mul_pos_right hq (sq_nonneg _)
  have htop : Tendsto (fun q => log (1/Gamma P q)) atTop atTop := by
    apply (Tendsto.pos_mul_atTop (by norm_num : (0:ℝ)<2) (B.log_width hP) B.action_top).congr'
    filter_upwards [B.action_top.eventually_gt_atTop 0] with q hq
    exact div_mul_cancel₀ _ hq.ne'
  apply ProfileBalance.rate_refinement hpos htop hG
  have hh := hP.width.mul ((((B.pole_weight_limit hP).mul hJ).mul
    (B.threshold_wall_limit.pow 2)).div_const B.endpointWeight)
  apply hh.congr'
  filter_upwards [B.K_top.eventually_gt_atTop 0] with q hk
  dsimp [poleNorm,tailNorm]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  have cancel : B.K q^2*(B.K q)⁻¹^2=1 := by rw [← mul_pow,mul_inv_cancel₀ hk.ne',one_pow]
  linear_combination (norm:=ring) (Gamma P q * B.poleWeight P q * ‖J q (P q)‖ * B.Fzero q^2 *
    ‖J q 0‖⁻¹ * B.endpointWeight⁻¹) * cancel

end ABCFormal.ProfileModel.Barrier
