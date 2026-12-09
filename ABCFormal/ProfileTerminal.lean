import ABCFormal.ProfileActionJoin
import ABCFormal.ProfileResonanceAction
import ABCFormal.ProfileTransferGrowth
import ABCFormal.Action

/-! The inverse impedance at the terminal barrier edge vanishes as the
barrier height grows. Positive mass on each terminal subinterval suffices.
The derivative of the actual zero-energy column has the same optical action
as its projectively weighted value. -/
noncomputable section
namespace ABCFormal.ProfileTerminal
open ProfileTransfer Set Filter Real
open scoped Topology Interval

variable {U : ℝ→ℝ} (h : FiniteProfile U) {D : ℝ} (hD : 0<D)
variable (hU : ∀ x ∈ Icc 0 D, 0≤U x)
variable (mass : ∀ s t, 0≤s → s<t → t≤D → 0<∫ x in s..t, U x)
include hD hU mass

theorem slope_pos {q : ℝ} (hq : 0<q) : 0<v h q D := by
  have hlo := slope_gain h hU q le_rfl hD.le le_rfl
  rw [c_zero,v_zero,sub_zero,mul_one] at hlo
  exact (mul_pos (sq_pos_of_pos hq) (mass 0 D le_rfl hD le_rfl)).trans_le hlo

/-- The terminal inverse impedance is negligible even at a flat edge.
Only the integrated mass of each preterminal subinterval enters. -/
theorem terminal_inverse_impedance :
    Tendsto (fun q => c h q D/v h q D) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  let δ := min (D/2) (e/2)
  have hd : 0<δ := lt_min (half_pos hD) (half_pos he)
  have hδ : δ≤e/2 := min_le_right _ _
  let s := D-δ
  have hs : 0≤s := by dsimp [s]; linarith [min_le_left (D/2) (e/2)]
  have hsD : s<D := by dsimp [s]; linarith
  let m := ∫ x in s..D, U x
  have hm : 0<m := mass s D hs hsD le_rfl
  have htop : Tendsto (fun q : ℝ => q^2*m) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).atTop_mul_const hm
  have hsmall := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop htop
  filter_upwards [eventually_gt_atTop (0:ℝ),hsmall.eventually_lt_const (half_pos he)] with q hq hε
  obtain ⟨hy,hv,_,_⟩ := positive_monotone h hU q
  have hl := slope_gain h hU q hs hsD.le le_rfl
  change q^2*c h q s*m ≤ _ at hl
  have hlow : q^2*m*c h q s ≤ v h q D := by
    linarith [hv s ⟨hs,hsD.le⟩,mul_right_comm (q^2) m (c h q s)]
  have hqm := mul_pos (sq_pos_of_pos hq) hm
  have hvD := slope_pos h hD hU mass hq
  have hfrac : c h q s/v h q D ≤ 1/(q^2*m) := by
    rw [div_le_div_iff₀ hvD hqm]
    linarith [mul_comm (q^2*m) (c h q s)]
  have hhi := (convex_chord h hU q hs hsD.le le_rfl).2
  have hb : c h q D/v h q D ≤ c h q s/v h q D + (D-s) := by
    rw [div_le_iff₀ hvD,add_mul,div_mul_cancel₀ _ hvD.ne']
    linarith
  rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos (zero_lt_one.trans_le (hy D ⟨hD.le,le_rfl⟩)) hvD)]
  change 1/(q^2*m)<e/2 at hε
  dsimp [s] at hb
  linarith

/-- Converts the logarithmic transfer estimate to the zero-energy slope,
using its positive Neumann initial condition and the interval estimates. -/
theorem slope_log_action {L : ℝ}
    (hstate : Tendsto (fun q => ProfileAction.logState (c h) (v h) q D/q) atTop (𝓝 L)) :
    Tendsto (fun q => log (v h q D)/q) atTop (𝓝 L) := by
  let W := fun q => c h q D+v h q D/q
  have hratio := terminal_inverse_impedance h hD hU mass
  have hbounds : ∀ᶠ q in atTop, -log q ≤ log (W q)-log (v h q D) ∧
      log (W q)-log (v h q D) ≤ log 2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ),hratio.eventually_lt_const zero_lt_one] with q hq hr
    have hq' : 0<q := zero_lt_one.trans_le hq
    have hv := slope_pos h hD hU mass hq'
    have hc := zero_lt_one.trans_le ((positive_monotone h hU q).1 D ⟨hD.le,le_rfl⟩)
    have hl : v h q D/q ≤ W q := le_add_of_nonneg_left hc.le
    have hu : W q ≤ 2*v h q D := by
      have h1 := (div_lt_one hv).mp hr
      have h2 := div_le_self hv.le hq
      dsimp [W]; linarith
    have low := Real.log_le_log (div_pos hv hq') hl
    have upp := Real.log_le_log ((div_pos hv hq').trans_le hl) hu
    rw [log_div hv.ne' hq'.ne'] at low
    rw [log_mul (by norm_num) hv.ne'] at upp
    exact ⟨by linarith,by linarith⟩
  have hlo := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.neg
  have hhi : Tendsto (fun q : ℝ => log 2/q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hΔ : Tendsto (fun q => (log (W q)-log (v h q D))/q) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hlo) hhi
    · filter_upwards [hbounds,eventually_gt_atTop (0:ℝ)] with q hb hq
      simpa [neg_div] using div_le_div_of_nonneg_right hb.1 hq.le
    · filter_upwards [hbounds,eventually_gt_atTop (0:ℝ)] with q hb hq
      exact div_le_div_of_nonneg_right hb.2 hq.le
  have ha := hstate.sub hΔ
  rw [sub_zero] at ha
  apply ha.congr
  intro q
  dsimp [W,ProfileAction.logState]
  ring

/-- Optical action of the actual Neumann transfer entry K, calculated from the
potential alone. The assumptions permit nonmonotone layers and endpoint zeros. -/
theorem slope_profile_action :
    Tendsto (fun q => log (v h q D)/q) atTop (𝓝 (∫ x in (0:ℝ)..D, sqrt (U x))) := by
  apply slope_log_action h hD hU mass
  have H : ProfileAction.PositiveFlow U (c h) (v h) 0 D := {
    nonneg := fun x hx => hU x (Ioo_subset_Icc_self hx)
    cont := fun q _ => ⟨(continuous_c h q).continuousOn,(continuous_v h q).continuousOn⟩
    cone := fun q _ x hx => ⟨zero_lt_one.trans_le ((positive_monotone h hU q).1 x hx),
      (positive_monotone h hU q).2.1 x hx⟩
    ode := fun q _ x _ => ⟨c_right h q x,v_right h q x⟩ }
  simpa [ProfileAction.logState,c_zero,v_zero] using ProfileAction.finiteProfile_limit h hD.le H

omit hD hU mass in
theorem upper_bound {U : ℝ→ℝ} (H : FiniteProfile U) (a b : ℝ) :
    ∃ M : ℝ, ∀ x ∈ Icc a b, U x ≤ M := by
  induction H with
  | smooth h =>
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image h.continuousOn
    exact ⟨M,fun x hx => hM (mem_image_of_mem _ hx)⟩
  | @glue U V d hu hv ih =>
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hv.continuousOn
    obtain ⟨N,hN⟩ := ih
    refine ⟨max M N,?_⟩
    intro x hx
    by_cases h : d≤x
    · exact (ite_eq_left h).le.trans ((hM (mem_image_of_mem _ hx)).trans (le_max_left _ _))
    · exact (ite_eq_right h).le.trans ((hN x hx).trans (le_max_right _ _))

end ABCFormal.ProfileTerminal
