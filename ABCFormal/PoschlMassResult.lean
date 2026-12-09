import ABCFormal.PoschlMassLower
import ABCFormal.PoschlLaunch
import ABCFormal.PoschlWellCut
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Passing from comparison estimates on fixed forbidden intervals to the
limiting action. The interval radius can be arbitrarily large after q→∞. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Real Set Filter
open scoped Topology

/-- Any rate below twice the full action is detected by a fixed interval of
finite radius and a fixed comparison exponent strictly below one. -/
theorem exists_forbidden_window {r : ℝ} (hr : r < 2) :
    ∃ ε R : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < R ∧
      r < 2*(1-ε)*2*Real.arctan (Real.sinh R)/Real.pi := by
  have ha : Tendsto (fun z : ℝ => Real.arctan (Real.sinh z)) atTop (𝓝 (Real.pi/2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp sinhOrderIso.tendsto_atTop
  have hz := (tendsto_const_nhds (x:=(1:ℝ))).sub
    (tendsto_inv_atTop_zero : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0))
  have h := ((((hz.const_mul 2).mul_const 2).mul ha).div_const Real.pi)
  have heq : 2*(1-0)*2*(Real.pi/2)/Real.pi = 2 := by field_simp; ring
  rw [heq] at h
  obtain ⟨R,hR,h⟩ := ((eventually_gt_atTop (1:ℝ)).and (h.eventually (lt_mem_nhds hr))).exists
  exact ⟨R⁻¹,R,inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ hR,by linarith,h⟩

/-- Sharp lower action from the family of WKB subsolutions. Constants depending
on the finite comparison interval are harmless in the first limit q→∞. -/
theorem lower_mass_action_of_windows {m d : ℝ → ℝ}
    (hd : ∀ᶠ q : ℝ in atTop, 0 < d q)
    (hlog : Tendsto (fun q : ℝ => Real.log (d q)/q) atTop (𝓝 0))
    (hbound : ∀ ε R : ℝ, 0 < ε → ε < 1 → 0 < R → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ q : ℝ in atTop, C*(d q)^2*Real.exp (2*(1-ε)*q*2*Real.arctan (Real.sinh R)) ≤ m q) :
    ∀ r : ℝ, r < 2 → ∀ᶠ q : ℝ in atTop, r < Real.log (m q)/(Real.pi*q) := by
  have hS : Tendsto (fun q : ℝ => Real.pi*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  intro r hr
  obtain ⟨ε,R,he,he',hR,hrate⟩ := exists_forbidden_window hr
  obtain ⟨C,hC,hw⟩ := hbound ε R he he' hR
  let a := 2*(1-ε)*2*Real.arctan (Real.sinh R)
  have h := (((tendsto_const_nhds (x:=Real.log C)).div_atTop hS).add
    (hlog.const_mul (2/Real.pi))).add_const (a/Real.pi)
  simp only [mul_zero,zero_add] at h
  filter_upwards [h.eventually (lt_mem_nhds hrate),hd,hw,eventually_gt_atTop (0:ℝ)] with q hh hD hb hq
  have hbound := Real.log_le_log (mul_pos (mul_pos hC (sq_pos_of_pos hD)) (Real.exp_pos _)) hb
  rw [Real.log_mul (mul_pos hC (sq_pos_of_pos hD)).ne' (Real.exp_ne_zero _),Real.log_exp,
    Real.log_mul hC.ne' (sq_pos_of_pos hD).ne',Real.log_pow] at hbound
  change r < _ at hh
  apply lt_of_lt_of_le hh
  apply le_trans (b:=(Real.log C+2*Real.log (d q)+2*(1-ε)*q*2*Real.arctan (Real.sinh R))/(Real.pi*q))
  · apply le_of_eq
    dsimp [a]
    field_simp [Real.pi_ne_zero,hq.ne']
  · exact div_le_div_of_nonneg_right (by simpa using hbound) (mul_pos Real.pi_pos hq).le

private def launchX (c q : ℝ) := Real.log (c*q)+Real.log (q/Real.sqrt (1/8))
private def launchMin (c q : ℝ) := Real.exp (-(launchX c q))/2

private theorem launchMin_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ => Real.log (launchMin c q)/q) atTop (𝓝 0) := by
  have hlog : Tendsto (fun q : ℝ => Real.log q / q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hl := ((tendsto_const_nhds (x:=-Real.log c+Real.log (Real.sqrt (1/8))-Real.log 2)).div_atTop
    (tendsto_id : Tendsto (fun q : ℝ => q) atTop atTop)).sub (hlog.const_mul 2)
  simp only [mul_zero,sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  rw [launchMin, Real.log_div (Real.exp_ne_zero _) (by norm_num),Real.log_exp,launchX,
    Real.log_mul hc.ne' hq.ne',Real.log_div hq.ne' (by positivity), id_eq]
  ring

private theorem raw_mass_rate_from_launch {p : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ q : ℝ in atTop, ‖p q‖ ≤ 1/2)
    (hlaunch : ∀ᶠ q : ℝ in atTop, 1/2 ≤
      ‖rightJost (q^2) (Real.log (c*q)) (p q) (launchX c q) /
        Complex.exp (Complex.I*(p q)*(launchX c q))‖)
    (hW : ∀ ε R : ℝ, 0 < ε → ε < 1 → 0 < R →
      ∀ᶠ q : ℝ in atTop,
      ((1-ε)/(2*Real.cosh R))^2*‖rightJost (q^2) (Real.log (c*q)) (p q) (launchX c q)‖^2*
        Real.exp (2*(1-ε)*q*(2*Real.arctan (Real.sinh R))-4*R) ≤ rawMass q c (p q)) :
    Tendsto (fun q : ℝ => Real.log (rawMass q c (p q))/(Real.pi*q)) atTop (𝓝 2) := by
  have hs : 0 < Real.sqrt (1/8) := by positivity
  have hx : ∀ᶠ q : ℝ in atTop, 0 ≤ launchX c q := by
    filter_upwards [(tendsto_id.const_mul_atTop hc).eventually_ge_atTop 1,
      eventually_ge_atTop (Real.sqrt (1/8))] with q hq h₁
    exact add_nonneg (Real.log_nonneg hq) (Real.log_nonneg ((one_le_div hs).2 h₁))
  have hmin : ∀ᶠ q : ℝ in atTop, launchMin c q ≤
      ‖rightJost (q^2) (Real.log (c*q)) (p q) (launchX c q)‖ := by
    filter_upwards [hp,hlaunch,hx] with q hq hl hX
    rw [norm_div] at hl
    have hr := (le_div_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _))).mp hl
    apply le_trans _ hr
    rw [Complex.norm_exp]
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,mul_zero,sub_zero,zero_sub]
    unfold launchMin
    rw [div_eq_inv_mul, one_div]
    have hpI : (p q).im ≤ 1 := (Complex.im_le_norm _).trans (hq.trans (by norm_num))
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hpI) hX]
  apply tendsto_order.mpr
  refine ⟨lower_mass_action_of_windows (d:=launchMin c)
    (Eventually.of_forall (fun q => by unfold launchMin; positivity)) (launchMin_log hc) ?_,
    raw_mass_upper_action hc hp⟩
  intro ε R hε hε' hR
  let D := (1-ε)/(2*Real.cosh R)
  have hD : 0 < D := div_pos (sub_pos.mpr hε') (mul_pos (by norm_num) (Real.cosh_pos R))
  refine ⟨D^2*Real.exp (-(4*R)),by positivity,?_⟩
  filter_upwards [hmin,hW ε R hε hε' hR] with q hd hbound
  apply le_trans _ hbound
  let w := 2*(1-ε)*q*(2*Real.arctan (Real.sinh R))
  rw [show Real.exp (w-4*R) = Real.exp w * Real.exp (-(4*R)) by
    rw [← Real.exp_add,sub_eq_add_neg]]
  have hh := pow_le_pow_left₀ (by unfold launchMin; positivity) hd 2
  calc
    _ = D^2*(launchMin c q)^2*(Real.exp (2*(1-ε)*q*(2*Real.arctan (Real.sinh R)))*Real.exp (-(4*R))) := by
      rw [show 2*(1-ε)*q*2*Real.arctan (Real.sinh R)=2*(1-ε)*q*(2*Real.arctan (Real.sinh R)) by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (sq_nonneg _)) (by positivity)

/-- Uniform sharp mass exponent for every complex momentum path converging
to an interior point of the low-energy real interval. Neither a resonance
condition nor a convergence rate of the imaginary part is used here. -/
theorem cavity_mass_action {p : ℝ → ℂ} {p₀ c : ℝ} (hc : 0 < c)
    (hp₀ : 0 ≤ p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ))) :
    Tendsto (fun q : ℝ => Real.log (rawMass q c (p q))/(Real.pi*q)) atTop (𝓝 2) := by
  have hp : ‖(p₀:ℂ)‖ < 1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp₀]
  have hd := (hlim.norm.eventually (gt_mem_nhds hp)).mono fun _ hh => hh.le
  have launch := PoschlLaunch.launch_bounds hp₀ hp₁.le hlim (fun q => Real.log (c*q))
  apply raw_mass_rate_from_launch hc hd (launch.mono (fun _ hh => hh.1))
  intro ε R hε he' hR
  exact eventually_rawMass_lower hc hε he' hR.le hd (launch.mono (fun _ hh => hh.2))

/-- For an actual Dirichlet pole tending to a fixed real wavenumber in
(0,1/2), the half-line width costs two actions. The proof constructs both
bounds on the interior mass; no width/transmission comparison is an input. -/
theorem cavity_pole_width_action {p : ℝ → ℂ} {p₀ c : ℝ} (hc : 0 < c)
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (Real.log (c*q)) (p q) 0 = 0) :
    Tendsto (fun q : ℝ => Real.log (1/(-2*((p q)^2).im))/(Real.pi*q)) atTop (𝓝 2) := by
  have hp : ‖(p₀:ℂ)‖ < 1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀]
  exact (cavity_width_iff_raw_mass hp₀ hc hlim hp hzero 2).2 (cavity_mass_action hc hp₀.le hp₁ hlim)

/-- Two observables of the same outgoing pole. Each weight is projected in
the observable where its decay law is tested. The fixed compact ground-to-ground
amplitude has coefficient ten, while the norm over the entire well up to the
crest has coefficient nine for the same inner preparation and pole. -/
theorem cavity_pole_envelopes {p : ℝ → ℂ} {p₀ c R : ℝ} (hc : 0 < c)
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (Real.log (c*q)) (p q) 0 = 0)
    (hR : 0 ≤ R) {ψ : ℝ → ℝ} (hC : ContinuousOn ψ (Icc 0 R))
    (hψ : ∀ x ∈ Icc 0 R, 0 ≤ ψ x) (hsource : 0 < ∫ x : ℝ in (0)..R, x*ψ x)
    {a b : ℝ → ℝ} (ha : ∀ᶠ q in atTop, 0 < a q) (hb : ∀ᶠ q in atTop, 0 < b q)
    (hinner : Tendsto (fun q : ℝ => Real.log (a q)/(Real.pi*q)) atTop (𝓝 0))
    (hwell : Tendsto (fun q : ℝ => Real.log (b q)/(Real.pi*q)) atTop (𝓝 0)) :
    let γ := fun q => -2*((p q)^2).im
    Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (a q)
      (innerCutConstant*‖preparedZeroDensity (q^2) (Real.log (c*q)) R ψ‖) (γ q))/(Real.pi*q))
      atTop (𝓝 10) ∧
    Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (b q)
      (crestCutNorm q (Real.log (c*q)) R ψ) (γ q))/(Real.pi*q)) atTop (𝓝 9) := by
  have hw := cavity_pole_width_action hc hp₀ hp₁ hlim hzero
  exact ⟨fixed_preparation_envelope hc hR hC hψ hsource ha hinner hw,
    crest_well_preparation_envelope hc hR hC hψ hsource hb hwell hw⟩

end ABCFormal.PoschlSeries
