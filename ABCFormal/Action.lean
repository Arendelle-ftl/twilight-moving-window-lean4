import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The positive variables are in fixed dimensionless time units.
The envelope uses the norm of the resonance and the norm of the leading
threshold coefficient. All limits may be taken along an arbitrary filter. -/

noncomputable section

namespace ABCFormal.Action

open Filter Set Real
open scoped Topology

def balance (x : ℝ) : ℝ := x - 3 * Real.log x

def balanceData (a d γ : ℝ) : ℝ := 2 * Real.log (a / d) + 3 * Real.log (1 / γ)

theorem envelope_iff {a d γ x : ℝ} (ha : 0 < a) (hd : 0 < d) (hγ : 0 < γ)
    (hx : 0 < x) :
    a * Real.exp (-x / 2) = d * (γ / x) ^ (3 / 2 : ℝ) ↔
      balance x = balanceData a d γ := by
  have h₁ : 0 < a * Real.exp (-x / 2) := mul_pos ha (Real.exp_pos _)
  have h₂ : 0 < d * (γ / x) ^ (3 / 2 : ℝ) := mul_pos hd (Real.rpow_pos_of_pos (div_pos hγ hx) _)
  have hlog : ∀ u v : ℝ, 0 < u → 0 < v → (u = v ↔ Real.log u = Real.log v) := by
    intro u v hu hv
    constructor
    · exact congrArg Real.log
    · intro h
      simpa only [Real.exp_log hu, Real.exp_log hv] using congrArg Real.exp h
  rw [hlog _ _ h₁ h₂, Real.log_mul ha.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_mul hd.ne' (Real.rpow_pos_of_pos (div_pos hγ hx) _).ne',
    Real.log_rpow (div_pos hγ hx), Real.log_div hγ.ne' hx.ne']
  simp only [balance, balanceData, Real.log_div ha.ne' hd.ne',
    Real.log_div one_ne_zero hγ.ne', Real.log_one]
  constructor <;> intro h <;> linarith

theorem balance_strictMonoOn : StrictMonoOn balance (Set.Ici 3) := by
  intro x hx y _ hxy
  change 3 ≤ x at hx
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hquot : 1 < y / x := (one_lt_div hx').2 hxy
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hy' hx') (ne_of_gt hquot)
  have hlogpos := Real.log_pos hquot
  have hmul := mul_lt_mul_of_pos_left hlog hx'
  have heq : x * (y / x - 1) = y - x := by field_simp [hx'.ne']
  rw [heq] at hmul
  have hscaled : 3 * Real.log (y / x) ≤ x * Real.log (y / x) :=
    mul_le_mul_of_nonneg_right hx hlogpos.le
  rw [Real.log_div hy'.ne' hx'.ne'] at hmul hscaled
  unfold balance
  linarith

theorem balance_ratio : Tendsto (fun x : ℝ => balance x / x) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h : Tendsto (fun x : ℝ => 1 - 3 * (Real.log x / x)) atTop (𝓝 (1 - 3 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hlog)
  rw [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  unfold balance
  field_simp [hx.ne']

private theorem tends_top_from_ratio {ι : Type*} {l : Filter ι} {f s : ι → ℝ}
    {c : ℝ} (hc : 0 < c) (hs : Tendsto s l atTop)
    (hR : Tendsto (fun i => f i / s i) l (𝓝 c)) : Tendsto f l atTop := by
  apply (Tendsto.pos_mul_atTop hc hR hs).congr'
  filter_upwards [hs.eventually_gt_atTop 0] with i hi
  exact div_mul_cancel₀ _ hi.ne'

theorem balance_atTop : Tendsto balance atTop atTop :=
  tends_top_from_ratio zero_lt_one tendsto_id balance_ratio

theorem existsUnique_late {D : ℝ} (hD : balance 3 < D) :
    ∃! x : ℝ, 3 < x ∧ balance x = D := by
  obtain ⟨b, hb, hFb⟩ := ((eventually_ge_atTop (3 : ℝ)).and
    (balance_atTop.eventually_ge_atTop D)).exists
  have hcont : ContinuousOn balance (Set.Icc 3 b) := by
    apply continuous_id.continuousOn.sub
    apply continuous_const.continuousOn.mul
    exact Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1] : 0 < t)
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc hb hcont ⟨hD.le, hFb⟩
  have hstrict : 3 < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
  refine ⟨x, ⟨hstrict, heq⟩, ?_⟩
  exact fun y hy => balance_strictMonoOn.injOn hy.1.le hstrict.le (hy.2.trans heq.symm)

/-- The choice below the minimum is a totalization. All late-branch results
operate above the minimum, where the solution is unique. -/
def lateRoot (D : ℝ) : ℝ :=
  if h : balance 3 < D then Classical.choose (existsUnique_late h).exists else 3

theorem lateRoot_spec {D : ℝ} (hD : balance 3 < D) :
    3 < lateRoot D ∧ balance (lateRoot D) = D := by
  simpa only [lateRoot, dite_eq_left hD] using Classical.choose_spec (existsUnique_late hD).exists

theorem lateRoot_spec_of_gt {D : ℝ} (h : 3 < lateRoot D) :
    balance (lateRoot D) = D := by
  by_cases hD : balance 3 < D
  · exact (lateRoot_spec hD).2
  · simp [lateRoot, hD] at h

theorem lateRoot_atTop : Tendsto lateRoot atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [eventually_gt_atTop (balance 3)] with D hD
  obtain ⟨hx, eqn⟩ := lateRoot_spec hD
  have hlog : 0 ≤ Real.log (lateRoot D) := Real.log_nonneg (by linarith)
  change D ≤ lateRoot D
  unfold balance at eqn
  linarith

theorem lateRoot_ratio : Tendsto (fun D : ℝ => lateRoot D / D) atTop (𝓝 1) := by
  have h := (balance_ratio.comp lateRoot_atTop).inv₀ one_ne_zero
  simp only [inv_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (balance 3)] with D hD
  change (balance (lateRoot D) / lateRoot D)⁻¹ = lateRoot D / D
  rw [(lateRoot_spec hD).2, inv_div]

theorem lateRoot_refined :
    Tendsto (fun D : ℝ => lateRoot D - D - 3 * Real.log D) atTop (𝓝 0) := by
  have hlog := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp lateRoot_ratio
  have h : Tendsto (fun D : ℝ => 3 * Real.log (lateRoot D / D)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.log_one, mul_zero] using
      (tendsto_const_nhds (x := (3:ℝ))).mul hlog
  apply h.congr'
  filter_upwards [eventually_gt_atTop (balance 3), eventually_gt_atTop (0:ℝ)] with D hD hpos
  obtain ⟨hx, heq⟩ := lateRoot_spec hD
  rw [Real.log_div (ne_of_gt (by linarith : 0 < lateRoot D)) hpos.ne']
  unfold balance at heq
  linarith

/-- Taking the late root preserves every strictly positive leading
coefficient relative to a divergent action scale. No asymptotic root
hypothesis is supplied to this theorem. -/
theorem lateRoot_scale_iff {ι : Type*} {l : Filter ι} {D S : ι → ℝ}
    {c : ℝ} (hc : 0 < c) (hS : Tendsto S l atTop) :
    Tendsto (fun i => lateRoot (D i) / S i) l (𝓝 c) ↔
      Tendsto (fun i => D i / S i) l (𝓝 c) := by
  constructor
  · intro h
    have hX : Tendsto (fun i => lateRoot (D i)) l atTop := tends_top_from_ratio hc hS h
    have hp := (balance_ratio.comp hX).mul h
    rw [one_mul] at hp
    apply hp.congr'
    filter_upwards [hX.eventually_gt_atTop 3] with i hi
    change (balance (lateRoot (D i)) / lateRoot (D i)) * (lateRoot (D i) / S i) = D i / S i
    rw [lateRoot_spec_of_gt hi]
    exact div_mul_div_cancel₀ (ne_of_gt (by linarith : 0 < lateRoot (D i)))
  · intro h
    have hD := tends_top_from_ratio hc hS h
    have hp := (lateRoot_ratio.comp hD).mul h
    rw [one_mul] at hp
    apply hp.congr'
    filter_upwards [hD.eventually_gt_atTop 0] with i hi
    change (lateRoot (D i) / D i) * (D i / S i) = lateRoot (D i) / S i
    exact div_mul_div_cancel₀ hi.ne'

/-- Two different suppressions need not give coefficient ten. For instance,
width action two and normalized threshold action twice ρ give six plus four ρ. -/
theorem balanceData_scale {ι : Type*} {l : Filter ι} {S a d γ : ι → ℝ} {q w : ℝ}
    (htail : Tendsto (fun i => Real.log (a i / d i) / S i) l (𝓝 q))
    (hwidth : Tendsto (fun i => Real.log (1 / γ i) / S i) l (𝓝 w)) :
    Tendsto (fun i => balanceData (a i) (d i) (γ i) / S i) l (𝓝 (2*q+3*w)) := by
  apply (((tendsto_const_nhds (x := (2:ℝ))).mul htail).add
    ((tendsto_const_nhds (x := (3:ℝ))).mul hwidth)).congr
  intro i
  dsimp [balanceData]
  ring

theorem coefficient_of_two_actions {ι : Type*} {l : Filter ι} {S a d γ : ι → ℝ} {q w : ℝ}
    (hS : Tendsto S l atTop) (hpos : 0 < 2*q+3*w)
    (htail : Tendsto (fun i => Real.log (a i / d i) / S i) l (𝓝 q))
    (hwidth : Tendsto (fun i => Real.log (1 / γ i) / S i) l (𝓝 w)) :
    Tendsto (fun i => lateRoot (balanceData (a i) (d i) (γ i)) / S i) l (𝓝 (2*q+3*w)) :=
  (lateRoot_scale_iff hpos hS).2 (balanceData_scale htail hwidth)

/-- In the positive-parameter regime the actual envelope equation eventually has a
unique late root, and it is exactly the canonical solution used in the limit. -/
theorem eventually_unique_envelope {ι : Type*} {l : Filter ι} {S a d γ : ι → ℝ} {q w : ℝ}
    (hS : Tendsto S l atTop) (hpos : 0 < 2*q+3*w)
    (hphysical : ∀ᶠ i in l, 0 < a i ∧ 0 < d i ∧ 0 < γ i)
    (htail : Tendsto (fun i => Real.log (a i / d i) / S i) l (𝓝 q))
    (hwidth : Tendsto (fun i => Real.log (1 / γ i) / S i) l (𝓝 w)) :
    ∀ᶠ i in l, ∀ x : ℝ,
      (3 < x ∧ a i * Real.exp (-x/2) = d i * (γ i/x)^(3/2:ℝ)) ↔
        x = lateRoot (balanceData (a i) (d i) (γ i)) := by
  have htop := tends_top_from_ratio hpos hS (balanceData_scale htail hwidth)
  filter_upwards [hphysical, htop.eventually_gt_atTop (balance 3)] with i hi hD
  obtain ⟨ha, hd, hg⟩ := hi
  obtain ⟨hroot, hval⟩ := lateRoot_spec hD
  intro x
  constructor
  · rintro ⟨hx, heq⟩
    exact balance_strictMonoOn.injOn hx.le hroot.le
      (((envelope_iff ha hd hg (by linarith)).1 heq).trans hval.symm)
  · rintro rfl
    exact ⟨hroot, (envelope_iff ha hd hg (by linarith)).2 hval⟩

/-- Given the resonance width action, ten actions in lifetime units are
equivalent to the action of the ratio of the threshold and pole envelopes. -/
theorem coefficient_ten_iff {ι : Type*} {l : Filter ι} {S a d γ : ι → ℝ}
    (hS : Tendsto S l atTop)
    (hwidth : Tendsto (fun i => Real.log (1 / γ i) / S i) l (𝓝 2)) :
    Tendsto (fun i => lateRoot (balanceData (a i) (d i) (γ i)) / S i) l (𝓝 10) ↔
      Tendsto (fun i => Real.log (a i / d i) / S i) l (𝓝 2) := by
  rw [lateRoot_scale_iff (by norm_num : (0:ℝ) < 10) hS]
  constructor
  · intro h
    have hh := (h.sub ((tendsto_const_nhds (x := (3 : ℝ))).mul hwidth)).div_const 2
    norm_num at hh
    apply hh.congr
    intro i
    dsimp [balanceData]
    simp only [one_div, Real.log_inv]
    ring
  · intro h
    have hh := ((tendsto_const_nhds (x := (2:ℝ))).mul h).add
      ((tendsto_const_nhds (x := (3:ℝ))).mul hwidth)
    norm_num at hh
    apply hh.congr
    intro i
    dsimp [balanceData]
    simp only [one_div, Real.log_inv]
    ring

/-- A finite positive prefactor carries zero action at a divergent scale. -/
theorem log_over_scale_of_pos_limit {ι : Type*} {l : Filter ι} {P S : ι → ℝ} {p : ℝ}
    (hp : 0 < p) (hP : Tendsto P l (𝓝 p)) (hS : Tendsto S l atTop) :
    Tendsto (fun i => Real.log (P i) / S i) l (𝓝 0) := by
  have ht := ((Real.continuousAt_log hp.ne').tendsto.comp hP).mul
    (tendsto_inv_atTop_zero.comp hS)
  simpa [div_eq_mul_inv, Function.comp_def] using ht

/-- Convert a WKB product (possibly with polynomial prefactors) into the log
action entering the twilight theorem. -/
theorem product_action {ι : Type*} {l : Filter ι} {v P T S : ι → ℝ} {r : ℝ}
    (heq : ∀ᶠ i in l, 0 < P i ∧ v i = P i * Real.exp (-2*T i))
    (hP : Tendsto (fun i => Real.log (P i) / S i) l (𝓝 0))
    (hT : Tendsto (fun i => T i / S i) l (𝓝 r)) :
    Tendsto (fun i => Real.log (1 / v i) / S i) l (𝓝 (2*r)) := by
  have h := ((tendsto_const_nhds (x := (2:ℝ))).mul hT).sub hP
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [heq] with i hi
  obtain ⟨hpos, hv⟩ := hi
  rw [hv, Real.log_div one_ne_zero (mul_pos hpos (Real.exp_pos _)).ne', Real.log_one,
    Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

end ABCFormal.Action
