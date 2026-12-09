import ABCFormal.PoschlFullResidue
import ABCFormal.PoschlCapTwilight

/-! The full L² norm of the exact pole residue on either physical observation
window. Its logarithmic action follows from the pole mode, the complete
source projection, and the derivative of the wall Jost denominator. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries
open ABCFormal.PoschlTeller

def cappedPoleVector (q c : ℝ) (p : ℂ) (ψ : ℝ → ℝ) (x : ℝ) : ℂ :=
  poleFactor (q^2) (log (c*q)) p*pairRegular (q^2) (log (c*q)) p x*fullPoleCoupling q c p ψ

def cappedPoleNorm (q c R : ℝ) (p : ℂ) (ψ : ℝ → ℝ) : ℝ :=
  sqrt (∫ x in (0:ℝ)..R, ‖cappedPoleVector q c p ψ x‖^2)

theorem cappedPoleNorm_factor (q c R : ℝ) (p : ℂ) (ψ : ℝ → ℝ) :
    cappedPoleNorm q c R p ψ =
      ‖poleFactor (q^2) (log (c*q)) p‖ * ‖fullPoleCoupling q c p ψ‖ * poleWindowNorm q c R p := by
  let F := ‖poleFactor (q^2) (log (c*q)) p‖ * ‖fullPoleCoupling q c p ψ‖
  have h (x : ℝ) : ‖cappedPoleVector q c p ψ x‖^2 = F^2*‖pairRegular (q^2) (log (c*q)) p x‖^2 := by
    simp only [cappedPoleVector,F,norm_mul]; ring
  simp only [cappedPoleNorm,h,intervalIntegral.integral_const_mul,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs,abs_of_nonneg (by dsimp [F];positivity : 0≤F),poleWindowNorm]
  rfl

theorem full_residue_action {c p₀ r : ℝ} {R : ℝ → ℝ} {p : ℝ → ℂ} {ψ : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (log (c*q)) (p q) 0 = 0)
    (hr : 0 < r) (hR : ∀ᶠ q in atTop, r ≤ R q ∧ R q ≤ log (c*q))
    {m M : ℝ} (hm : 0 < m) (hC : ∀ᶠ q in atTop, m ≤ ‖fullPoleCoupling q c (p q) (ψ q)‖ ∧
       ‖fullPoleCoupling q c (p q) (ψ q)‖ ≤ M) :
    Tendsto (fun q : ℝ => log (cappedPoleNorm q c (R q) (p q) (ψ q))/(π*q)) atTop (𝓝 0) ∧
      ∀ᶠ q in atTop, 0 < cappedPoleNorm q c (R q) (p q) (ψ q) := by
  obtain ⟨hf,hfp⟩ := cavity_pole_factor_action hc hp₀ hp₁ hlim hzero
  obtain ⟨hn,hnp⟩ := pole_window_action hc hp₀ hp₁ hlim hzero hr hR
  have hh := (hf.add (log_squeeze hm hC)).add hn
  simp only [add_zero] at hh
  have hcp := hC.mono (fun q hq => hm.trans_le hq.1)
  constructor
  · apply hh.congr'
    filter_upwards [hfp,hnp,hcp] with q hf hn hc
    rw [cappedPoleNorm_factor,Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hf.1) hc.ne') hn.ne',
      Real.log_mul (norm_ne_zero_iff.mpr hf.1) hc.ne']
    ring
  · filter_upwards [hfp,hnp,hcp] with q hf hn hc
    rw [cappedPoleNorm_factor]
    exact mul_pos (mul_pos (norm_pos_iff.mpr hf.1) hc) hn

/-- Given the full source bounds, both true residue actions and the width
follow from the physical branch. No projected-residue estimate is assumed. -/
theorem capped_pole_twilight_of_coupling {c E p₀ : ℝ} {eig : ℝ → ℝ} {p : ℝ → ℂ} {ψ dψ : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hE : 0 ≤ E) (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (log (c*q)) (p q) 0 = 0)
    (hprep : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q))
    {m M : ℝ} (hm : 0 < m) (hC : ∀ᶠ q in atTop, m ≤ ‖fullPoleCoupling q c (p q) (ψ q)‖ ∧
       ‖fullPoleCoupling q c (p q) (ψ q)‖ ≤ M) :
    let B := fun q : ℝ => log (c*q)
    let R := fun q : ℝ => allowedEdge q (B q) (eig q)
    let γ := fun q => -2*((p q)^2).im
    (Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (cappedPoleNorm q c (R q) (p q) (ψ q))
      (cappedCutNorm q (B q) (R q) (ψ q)) (γ q))/(π*q)) atTop (𝓝 10))
    ∧ Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (cappedPoleNorm q c (B q) (p q) (ψ q))
      (cappedCutNorm q (B q) (B q) (ψ q)) (γ q))/(π*q)) atTop (𝓝 9) := by
  let B := fun q : ℝ => log (c*q)
  let R := fun q : ℝ => allowedEdge q (B q) (eig q)
  have hB : Tendsto B atTop atTop := tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hwin : ∀ᶠ q in atTop, 1/(1+E) ≤ R q ∧ R q ≤ log (c*q) := by
    filter_upwards [hprep,eventually_ge_atTop (max 4 (E+4)),hB.eventually_ge_atTop (preparationRadius c E)] with q hq hq' hb
    obtain ⟨h1,h2⟩ := capped_allowed_edge_bounds hc hq' hb hq
    exact ⟨h1,h2.trans hb⟩
  obtain ⟨hAllowed,ha⟩ := full_residue_action hc hp₀ hp₁ hlim hzero (show 0<1/(1+E) by positivity) hwin hm hC
  obtain ⟨hCrest,hb⟩ := full_residue_action hc hp₀ hp₁ hlim hzero (r:=1) (by norm_num)
    ((hB.eventually_ge_atTop 1).mono fun q hq => (show 1 ≤ B q ∧ B q ≤ log (c*q) from ⟨hq,le_rfl⟩)) hm hC
  exact capped_window_twilight_limits hc hE hprep (ha.and hb) hAllowed hCrest (cavity_pole_width_action hc hp₀ hp₁ hlim hzero)

end ABCFormal.PoschlSeries
