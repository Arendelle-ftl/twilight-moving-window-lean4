import ABCFormal.PoschlSlopeResult
import ABCFormal.PoschlPoleInner
import ABCFormal.PoschlResidue

/-! Fixed inner preparations and two physical observation regions for
a low-energy outgoing Dirichlet branch. Both pole weights come from the
Green residue of the same pole. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Real MeasureTheory
open scoped Topology

def regularWellMass (q c : ℝ) (p : ℂ) : ℝ :=
  ∫ x : ℝ in (0)..Real.log (c*q), ‖pairRegular (q^2) (Real.log (c*q)) p x‖^2

private theorem regularWellMass_bounds {c q : ℝ} {p : ℂ} (hc : 0 < c) (hq : 1 ≤ q)
    (hp : ‖p‖ ≤ 1/2) (hp₀ : p ≠ 0) (hB : poleInnerRadius c ≤ Real.log (c*q))
    (hz : rightJost (q^2) (Real.log (c*q)) p 0=0) :
    let ρ := poleInnerRadius c
    (ρ/4)^2*(ρ/2) ≤ regularWellMass q c p ∧
    regularWellMass q c p * ‖wallSlope q c p‖^2 ≤ rawMass q c p := by
  let ρ := poleInnerRadius c
  let B := Real.log (c*q)
  let f := pairRegular (q^2) B p
  have hρ : 0 < ρ := poleInnerRadius_pos _
  obtain ⟨v,_,_,hv⟩ := pairRegular_spatial_IVP (sq_nonneg q) hp hp₀ B
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hv t).1.continuousAt)
  have hI (a b : ℝ) : IntervalIntegrable (fun x => ‖f x‖^2) volume a b := (hf.norm.pow 2).intervalIntegrable a b
  have h1 : 0 ≤ ρ/2 := by positivity
  have h2 : ρ/2 ≤ ρ := by linarith
  have h3 : 0 ≤ B := hρ.le.trans hB
  constructor
  · change (ρ/4)^2*(ρ/2) ≤ _
    calc
      _ = ∫ _ : ℝ in (ρ/2)..ρ, (ρ/4)^2 := by simp;ring
      _ ≤ ∫ x : ℝ in (ρ/2)..ρ, ‖f x‖^2 := by
        apply intervalIntegral.integral_mono_on h2 (continuous_const.intervalIntegrable ..) (hI ..)
        intro x hx
        have hx0 := h1.trans hx.1
        have hloc := cavity_pairRegular_inner hc (by linarith : 0<q) hp hp₀ ⟨hx0,hx.2⟩
        have hdiff := norm_sub_norm_le (x:ℂ) (f x)
        rw [norm_sub_rev,Complex.norm_of_nonneg hx0] at hdiff
        change ‖f x-(x:ℂ)‖ ≤ x/2 at hloc
        apply pow_le_pow_left₀ (by positivity)
        linarith [hx.1]
      _ ≤ _ := intervalIntegral.integral_mono_interval h1 h2 hB
        (Eventually.of_forall fun _ => sq_nonneg _) (hI ..)
  · let j := fun x : ℝ => Complex.normSq (rightJost (q^2) B p x)
    have hj : Continuous j := Complex.continuous_normSq.comp
      (continuous_iff_continuousAt.mpr (fun x => (rightJost_hasDerivAt (sq_nonneg q) hp B x).continuousAt))
    calc
      _ = ∫ x : ℝ in (0)..B, j x := by
        rw [regularWellMass, ← intervalIntegral.integral_mul_const]
        apply intervalIntegral.integral_congr
        intro x _
        rw [show j x = _ from congrArg Complex.normSq (pairRegular_at_pole (sq_nonneg q) hp hp₀ B hz x)]
        rw [Complex.normSq_mul, ← Complex.sq_norm, ← Complex.sq_norm]
        exact mul_comm _ _
      _ ≤ _ := intervalIntegral.integral_mono_interval (le_refl 0) h3
        (show B ≤ outerRadius q B from le_add_of_nonneg_right (by nlinarith [Real.log_nonneg hq]))
        (Eventually.of_forall (fun _ => Complex.normSq_nonneg _)) (hj.intervalIntegrable ..)

theorem regular_well_norm_action {p : ℝ → ℂ} {p₀ c : ℝ} (hc : 0 < c)
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (Real.log (c*q)) (p q) 0 = 0) :
    Tendsto (fun q : ℝ => Real.log (Real.sqrt (regularWellMass q c (p q)))/(Real.pi*q)) atTop (𝓝 0) ∧
    (∀ᶠ q in atTop, 0 < Real.sqrt (regularWellMass q c (p q))) := by
  let C := (poleInnerRadius c/4)^2*(poleInnerRadius c/2)
  have hC : 0 < C := by dsimp [C]; have := poleInnerRadius_pos c; positivity
  have hS : Tendsto (fun q : ℝ => Real.pi*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  have hp : ‖(p₀:ℂ)‖ < 1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀]
  have hlo : Tendsto (fun q : ℝ => Real.log C/(Real.pi*q)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hS
  obtain ⟨hD,_,hpos⟩ := cavity_pole_slope_actions hc hp₀ hp₁ hlim hzero
  have hhi := (cavity_mass_action hc hp₀.le hp₁ hlim).sub (hD.const_mul 2)
  norm_num at hhi
  have hB := Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hbounds : ∀ᶠ q : ℝ in atTop, C ≤ regularWellMass q c (p q) ∧
      regularWellMass q c (p q) * ‖wallSlope q c (p q)‖^2 ≤ rawMass q c (p q) := by
    filter_upwards [hzero,eventually_ge_atTop (1:ℝ),hlim.norm.eventually_le_const hp,
      hlim.eventually_ne (Complex.ofReal_ne_zero.mpr hp₀.ne'),hB.eventually_ge_atTop (poleInnerRadius c)]
      with q hz hq hp hkn hB'
    exact regularWellMass_bounds hc hq hp hkn hB' hz
  refine ⟨?_,hbounds.mono (fun q h => Real.sqrt_pos.mpr (hC.trans_le h.1))⟩
  have hmass : Tendsto (fun q : ℝ => Real.log (regularWellMass q c (p q))/(Real.pi*q)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    · filter_upwards [hbounds,eventually_gt_atTop (0:ℝ)] with q h hq
      exact div_le_div_of_nonneg_right (Real.log_le_log hC h.1) (mul_pos Real.pi_pos hq).le
    · filter_upwards [hbounds,hpos,eventually_gt_atTop (0:ℝ)] with q h hD hq
      have ht := Real.log_le_log (mul_pos (hC.trans_le h.1) (sq_pos_of_pos hD.1)) h.2
      rw [Real.log_mul (hC.trans_le h.1).ne' (sq_pos_of_pos hD.1).ne',Real.log_pow] at ht
      change _ ≤ _-2*(_/_)
      rw [le_sub_iff_add_le, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (by simpa using ht) (mul_pos Real.pi_pos hq).le
  have hh := hmass.div_const 2
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [hbounds] with q h
  rw [Real.log_sqrt (hC.trans_le h.1).le]
  ring

/-- Pole moduli for the projected scalar survival and the well detector.
The wave in both expressions has derivative one at the Dirichlet wall. -/
def innerPoleWeight (q c L : ℝ) (ψ : ℝ → ℝ) (p : ℂ) : ℝ :=
  ‖poleFactor (q^2) (Real.log (c*q)) p * poleInnerOverlap q c L ψ p ^ 2‖

def wellPoleWeight (q c L : ℝ) (ψ : ℝ → ℝ) (p : ℂ) : ℝ :=
  ‖poleFactor (q^2) (Real.log (c*q)) p * poleInnerOverlap q c L ψ p‖ *
    Real.sqrt (regularWellMass q c p)

/-- Two-sided spatial overlap bounds suffice for both pole weights. -/
theorem physical_pole_envelopes_of_bounds {p : ℝ → ℂ} {p₀ c L : ℝ} (hc : 0 < c)
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (Real.log (c*q)) (p q) 0 = 0)
    (hL : 0 < L) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hn : ∀ x ∈ Icc 0 L, 0 ≤ ψ x) (hw : ∃ x ∈ Ioo 0 L, 0 < ψ x)
    (hbound : ∃ m M : ℝ, 0<m ∧ ∀ᶠ q : ℝ in atTop,
      m ≤ ‖poleInnerOverlap q c L ψ (p q)‖ ∧ ‖poleInnerOverlap q c L ψ (p q)‖ ≤ M) :
    let γ := fun q => -2*((p q)^2).im
    Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (innerPoleWeight q c L ψ (p q))
      (innerCutConstant*‖preparedZeroDensity (q^2) (Real.log (c*q)) L ψ‖) (γ q))/(Real.pi*q))
      atTop (𝓝 10) ∧
    Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (wellPoleWeight q c L ψ (p q))
      (crestCutNorm q (Real.log (c*q)) L ψ) (γ q))/(Real.pi*q)) atTop (𝓝 9) := by
  let O := fun q => poleInnerOverlap q c L ψ (p q)
  let F := fun q => poleFactor (q^2) (Real.log (c*q)) (p q)
  have hm : 0 < ∫ x : ℝ in (0)..L, x*ψ x := by
    apply intervalIntegral.integral_pos hL (continuous_id.mul hψ).continuousOn
    · intro x hx; exact mul_nonneg hx.1.le (hn x ⟨hx.1.le,hx.2⟩)
    · obtain ⟨x,hx,hpos⟩ := hw; exact ⟨x,⟨hx.1.le,hx.2.le⟩,mul_pos hx.1 hpos⟩
  obtain ⟨m,M,hm',hbound⟩ := hbound
  have ho : ∀ᶠ q : ℝ in atTop, 0 < ‖O q‖ := hbound.mono (fun _ h => hm'.trans_le h.1)
  obtain ⟨hF,hfn⟩ := cavity_pole_factor_action hc hp₀ hp₁ hlim hzero
  obtain ⟨hW,hwn⟩ := regular_well_norm_action hc hp₀ hp₁ hlim hzero
  have hO₂ : Tendsto (fun q : ℝ => Real.log ‖(O q)^2‖/(Real.pi*q)) atTop (𝓝 0) := by
    apply log_squeeze (m:=m^2) (M:=M^2) (by positivity)
    filter_upwards [hbound] with q hq
    rw [norm_pow]
    exact ⟨pow_le_pow_left₀ (by positivity) hq.1 2,pow_le_pow_left₀ (norm_nonneg _) hq.2 2⟩
  have hO₁ : Tendsto (fun q => Real.log ‖O q‖/(Real.pi*q)) atTop (𝓝 0) := by
    have h := hO₂.div_const 2
    rw [zero_div] at h
    apply h.congr
    intro q
    rw [norm_pow,Real.log_pow]
    change (2:ℝ)*_/_/2=_
    dsimp [O]; ring
  apply cavity_pole_envelopes hc hp₀ hp₁ hlim hzero hL.le hψ.continuousOn hn hm
  · filter_upwards [hfn,ho] with q hf h
    exact norm_pos_iff.mpr (mul_ne_zero hf.1 (pow_ne_zero _ (norm_pos_iff.mp h)))
  · filter_upwards [hfn,ho,hwn] with q hf h h'
    exact mul_pos (norm_pos_iff.mpr (mul_ne_zero hf.1 (norm_pos_iff.mp h))) h'
  · have h := hF.add hO₂
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [hfn,ho] with q hf h
    change _ = Real.log ‖F q*(O q)^2‖/(Real.pi*q)
    rw [norm_mul (F q) _,Real.log_mul (norm_pos_iff.mpr hf.1).ne' (norm_pos_iff.mpr (pow_ne_zero _ (norm_pos_iff.mp h))).ne',add_div]
  · have h := (hF.add hO₁).add hW
    simp only [zero_add] at h
    apply h.congr'
    filter_upwards [hfn,ho,hwn] with q hf h h'
    change _ = Real.log (‖F q*O q‖* _)/(Real.pi*q)
    rw [norm_mul (F q) _,Real.log_mul (mul_pos (norm_pos_iff.mpr hf.1) h).ne' h'.ne',
      Real.log_mul (norm_pos_iff.mpr hf.1).ne' h.ne',add_div,add_div]

end ABCFormal.PoschlSeries
