import ABCFormal.PoschlFlux
import ABCFormal.Action
import Mathlib.Analysis.Normed.Group.Tannery

/-! At the exterior observation radius B+2 log q the outgoing logarithmic
derivative approaches ip along every low-energy momentum branch. The exact
finite-interval flux then identifies the width with the reciprocal of the
physical Gamow mass normalized at this radius. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set MeasureTheory Twilight
open scoped Topology

def outerRadius (q B : ℝ) := B+2*Real.log q
private def outerArgument (q : ℝ) := 1/(1+q^4)
private def ratio (q : ℝ) := 2*(1+q^2)*outerArgument q

private theorem argument_eq {q B : ℝ} (hq : 0 < q) :
    wallArgument B (outerRadius q B) = outerArgument q := by
  unfold wallArgument outerRadius outerArgument
  rw [add_sub_cancel_left, show 2*(2*Real.log q) = Real.log (q^4) by rw [Real.log_pow]; ring,
    Real.exp_log (pow_pos hq 4)]

private theorem argument_nonneg (q : ℝ) : 0 ≤ outerArgument q := by unfold outerArgument; positivity

private theorem ratio_limit : Tendsto ratio atTop (𝓝 0) := by
  have hi := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
    (tendsto_pow_atTop (n:=2) (by decide) : Tendsto (fun q:ℝ => q^2) atTop atTop)
  have hu : Tendsto (fun q : ℝ => 4/q^2) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def,div_eq_mul_inv] using hi.const_mul 4
  apply squeeze_zero' (Eventually.of_forall fun q => mul_nonneg (by positivity) (argument_nonneg q)) _ hu
  filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq
  change 2*(1+q^2)*(1/(1+q^4)) ≤ 4/q^2
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (q^2-1)]

private theorem term_estimate {q : ℝ} {p : ℂ} (hp : ‖p‖ ≤ 1/2) (j n : ℕ) :
    ‖term j (q^2) p (outerArgument q) n‖ ≤ (n:ℝ)^j*(ratio q)^n := by
  have hg := sq_nonneg q
  have bound (m : ℕ) : major (q^2) m ≤ (2*(1+q^2))^m := by
    induction m with
    | zero => simp [major]
    | succ m ih =>
      rw [major,pow_succ,div_le_iff₀ (by positivity)]
      calc
        _ ≤ (2*(1+q^2))^m * numerator (q^2) m :=
          mul_le_mul_of_nonneg_right ih (by unfold numerator; positivity)
        _ ≤ (2*(1+q^2))^m * (2*(1+q^2)*(((m:ℝ)+1)*((m:ℝ)+1/2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          unfold numerator
          nlinarith [sq_nonneg (m:ℝ),mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) hg,
            mul_nonneg (sq_nonneg (m:ℝ)) hg]
        _ = _ := by ring
  simp only [term,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (argument_nonneg q),ratio,mul_pow]
  calc
    _ ≤ ((n:ℝ)^j*(2*(1+q^2))^n)*(outerArgument q)^n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((coeff_bound hg hp n).trans (bound n)) (by positivity))
        (pow_nonneg (argument_nonneg q) n)
    _ = _ := by rw [mul_pow]; ring

private theorem moment_outer {p : ℝ → ℂ} (hp : ∀ᶠ q in atTop, ‖p q‖ ≤ 1/2) (j : ℕ) :
    Tendsto (fun q : ℝ => moment j (q^2) (p q) (outerArgument q)) atTop (𝓝 ((0:ℂ)^j)) := by
  let f : ℕ → ℂ := fun n => if n=0 then (0:ℂ)^j else 0
  have hsum : ∑' n, f n = (0:ℂ)^j := by rw [tsum_eq_single 0 (fun n hn => by simp [f,hn])]; simp [f]
  rw [← hsum]
  apply tendsto_tsum_of_dominated_convergence
    (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) j (r:=1/2) (by norm_num))
  · intro n
    by_cases hn : n=0
    · subst n; simp [term,coeff,f]
    · simp only [f, ite_eq_right hn]
      apply squeeze_zero_norm' (a:=fun q : ℝ => (n:ℝ)^j*ratio q^n)
      · exact hp.mono fun _ h => term_estimate h j n
      · simpa only [zero_pow hn,mul_zero] using (ratio_limit.pow n).const_mul ((n:ℝ)^j)
  · filter_upwards [hp,ratio_limit.eventually (gt_mem_nhds (by norm_num : 0 < (1/2:ℝ)))] with q hpq hr n
    exact (term_estimate hpq j n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (argument_nonneg q)) hr.le n) (by positivity))

/-- The exterior momentum is allowed to vary in both real and imaginary parts.
No rate of approach to a real energy is needed. -/
theorem exterior_log_derivative {p : ℝ → ℂ} {p₀ : ℂ} (hlim : Tendsto p atTop (𝓝 p₀))
    (hp : ‖p₀‖ < 1/2) (B : ℝ → ℝ) :
    Tendsto (fun q : ℝ =>
      rightJostSlope (q^2) (B q) (p q) (outerRadius q (B q)) /
      rightJost (q^2) (B q) (p q) (outerRadius q (B q))) atTop (𝓝 (Complex.I*p₀)) := by
  have hsmall := (hlim.norm.eventually (gt_mem_nhds hp)).mono fun x hx => hx.le
  have h₀ := moment_outer hsmall 0
  have h₁ := moment_outer hsmall 1
  simp only [moment_zero,pow_zero] at h₀
  simp only [pow_one] at h₁
  have hw : Tendsto outerArgument atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall argument_nonneg) _ ratio_limit
    filter_upwards with q
    exact le_mul_of_one_le_left (argument_nonneg q) (by nlinarith [sq_nonneg q] : 1 ≤ 2*(1+q^2))
  have hW : Tendsto (fun q => (outerArgument q:ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hw
  have H := (((hlim.const_mul Complex.I).mul h₀).add (((hW.sub_const 1).const_mul 2).mul h₁)).div h₀ one_ne_zero
  simp only [mul_one,mul_zero,add_zero,div_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  let t := outerRadius q (B q)
  let w : ℂ := outerArgument q
  change _ = Complex.exp (Complex.I*(p q)*t) *
    (Complex.I*(p q) * moment 0 (q^2) (p q) (wallArgument (B q) t) +
      2*((wallArgument (B q) t:ℂ)-1)*moment 1 (q^2) (p q) (wallArgument (B q) t)) /
    (Complex.exp (Complex.I*(p q)*t) * profile (q^2) (p q) (wallArgument (B q) t))
  rw [show wallArgument (B q) t=outerArgument q from argument_eq hq,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _),moment_zero]
  rfl

/-- Jost mass in the physical region inside the measurement radius,
normalized to unit exterior amplitude there. -/
def relativePoleMass (q B : ℝ) (p : ℂ) : ℝ :=
  (∫ x : ℝ in (0)..outerRadius q B, Complex.normSq (rightJost (q^2) B p x)) /
  Complex.normSq (rightJost (q^2) B p (outerRadius q B))

/-- An exact solution of the outgoing wall equation whose momentum tends
to a positive real p₀ satisfies Γ times the relative mass → 2p₀. -/
theorem width_relative_mass {p : ℝ → ℂ} {p₀ : ℝ} (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hp : ‖(p₀:ℂ)‖ < 1/2) (B : ℝ → ℝ)
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (B q) (p q) 0 = 0) :
    Tendsto (fun q : ℝ => (-2*((p q)^2).im)*relativePoleMass q (B q) (p q)) atTop (𝓝 (2*p₀)) := by
  have H := ((Complex.continuous_im.tendsto _).comp (exterior_log_derivative hlim hp B)).const_mul 2
  simp only [Complex.I_mul_im,Complex.ofReal_re] at H
  apply H.congr'
  filter_upwards [hzero,hlim.norm.eventually (gt_mem_nhds hp)] with q hz hq
  let w := rightJost (q^2) (B q) (p q) (outerRadius q (B q))
  let dw := rightJostSlope (q^2) (B q) (p q) (outerRadius q (B q))
  have h := dirichlet_pole_flux (sq_nonneg q) hq.le (B q) (outerRadius q (B q)) hz
  change _ = 2*spatialCurrent w dw at h
  change 2*(dw/w).im = (-2*((p q)^2).im)*(_/Complex.normSq w)
  rw [← mul_div_assoc,h]
  simp only [Complex.div_im,spatialCurrent,Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

/-- Along a family of actual outgoing zeros, the width has action r
exactly when the mass normalized by the exterior wave has action r. -/
theorem width_action_iff_mass_action {p : ℝ → ℂ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hlim : Tendsto p atTop (𝓝 (p₀:ℂ))) (hp : ‖(p₀:ℂ)‖ < 1/2) (B : ℝ → ℝ)
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (B q) (p q) 0 = 0) (r : ℝ) :
    Tendsto (fun q : ℝ => Real.log (1/(-2*((p q)^2).im))/(Real.pi*q)) atTop (𝓝 r) ↔
    Tendsto (fun q : ℝ => Real.log (relativePoleMass q (B q) (p q))/(Real.pi*q)) atTop (𝓝 r) := by
  have hS : Tendsto (fun q : ℝ => Real.pi*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  have hpos : 0 < 2*p₀ := by positivity
  have h := width_relative_mass hlim hp B hzero
  have hlog := Action.log_over_scale_of_pos_limit hpos h hS
  have hn := h.eventually_ne hpos.ne'
  constructor
  · intro hw
    have hh := hw.add hlog
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [hn] with q hq
    obtain ⟨hg,hm⟩ := mul_ne_zero_iff.mp hq
    rw [Real.log_div one_ne_zero hg,Real.log_one,Real.log_mul hg hm]
    ring
  · intro hm
    have hh := hm.sub hlog
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hn] with q hq
    obtain ⟨hg,hM⟩ := mul_ne_zero_iff.mp hq
    rw [Real.log_div one_ne_zero hg,Real.log_one,Real.log_mul hg hM]
    ring

/-- For the receding cavity B=log(cq), normalizing by the outgoing
wave at the chosen outer edge costs zero action. -/
theorem exterior_normSq_action {p : ℝ → ℂ} {p₀ : ℂ} (hlim : Tendsto p atTop (𝓝 p₀))
    (hp : ‖p₀‖ < 1/2) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ => Real.log (Complex.normSq (rightJost (q^2) (Real.log (c*q))
      (p q) (outerRadius q (Real.log (c*q)))))/(Real.pi*q)) atTop (𝓝 0) := by
  have hS : Tendsto (fun q : ℝ => Real.pi*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  have hsmall := (hlim.norm.eventually (gt_mem_nhds hp)).mono fun x hx => hx.le
  have h₀ := moment_outer hsmall 0
  simp only [moment_zero,pow_zero] at h₀
  have hn := h₀.norm
  rw [norm_one] at hn
  have hlog := Action.log_over_scale_of_pos_limit zero_lt_one hn hS
  have hln : Tendsto (fun q : ℝ => Real.log q / q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hR : Tendsto (fun q : ℝ => outerRadius q (Real.log (c*q))/(Real.pi*q)) atTop (𝓝 0) := by
    have hl := ((tendsto_const_nhds (x:=Real.log c)).div_atTop hS).add
      (hln.const_mul (3/Real.pi))
    simp only [mul_zero,add_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    rw [outerRadius,Real.log_mul hc.ne' hq.ne']
    ring
  have H := (((Complex.continuous_im.tendsto _).comp hlim).neg.mul hR).add hlog
  have HH := H.const_mul 2
  simp only [mul_zero,zero_add] at HH
  apply HH.congr'
  filter_upwards [h₀.eventually_ne one_ne_zero,eventually_gt_atTop (0:ℝ)] with q hz hq
  let B := Real.log (c*q)
  let R := outerRadius q B
  change _ = Real.log (Complex.normSq (rightJost (q^2) B (p q) R))/(Real.pi*q)
  rw [Complex.normSq_eq_norm_sq, Real.log_pow, rightJost, norm_mul, Complex.norm_exp,
    show wallArgument B R=outerArgument q from argument_eq hq,
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hz), Real.log_exp]
  simp only [Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,mul_zero,sub_zero,zero_sub,Function.comp_apply,R,B]
  ring

/-- The sole remaining mass condition can be imposed directly on the
unscaled square-integral of the true outgoing pole wave. -/
theorem cavity_width_iff_raw_mass {p : ℝ → ℂ} {p₀ c : ℝ} (hp₀ : 0 < p₀)
    (hc : 0 < c) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ))) (hp : ‖(p₀:ℂ)‖ < 1/2)
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (Real.log (c*q)) (p q) 0 = 0) (r : ℝ) :
    Tendsto (fun q : ℝ => Real.log (1/(-2*((p q)^2).im))/(Real.pi*q)) atTop (𝓝 r) ↔
    Tendsto (fun q : ℝ => Real.log (∫ x in (0:ℝ)..outerRadius q (Real.log (c*q)),
      Complex.normSq (rightJost (q^2) (Real.log (c*q)) (p q) x))/(Real.pi*q)) atTop (𝓝 r) := by
  let B := fun q => Real.log (c*q)
  rw [width_action_iff_mass_action hp₀ hlim hp B hzero r]
  have h := width_relative_mass hlim hp B hzero
  have hpos : 0 < 2*p₀ := by positivity
  have hn := h.eventually_ne hpos.ne'
  have hlog := exterior_normSq_action hlim hp hc
  constructor
  · intro hM
    have H := hM.add hlog
    rw [add_zero] at H
    apply H.congr'
    filter_upwards [hn] with q hq
    have h := (mul_ne_zero_iff.mp hq).2
    obtain ⟨hm,he⟩ := div_ne_zero_iff.mp h
    change Real.log (_/_)/(Real.pi*q)+_=_
    rw [Real.log_div hm he]
    ring
  · intro hm
    have H := hm.sub hlog
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [hn] with q hq
    obtain ⟨hm,he⟩ := div_ne_zero_iff.mp (mul_ne_zero_iff.mp hq).2
    change _=Real.log (_/_)/(Real.pi*q)
    rw [Real.log_div hm he]
    ring

/-- At every sufficiently high barrier the true Dirichlet branch has a
strictly positive width and lies on the outgoing lower momentum sheet. -/
theorem eventual_lower_halfplane {p : ℝ → ℂ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hlim : Tendsto p atTop (𝓝 (p₀:ℂ))) (hp : ‖(p₀:ℂ)‖ < 1/2) (B : ℝ → ℝ)
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (B q) (p q) 0 = 0)
    (hR : ∀ᶠ q : ℝ in atTop, 0 ≤ outerRadius q (B q)) :
    ∀ᶠ q : ℝ in atTop, 0 < -2*((p q)^2).im ∧ (p q).im < 0 := by
  have H := (width_relative_mass hlim hp B hzero).eventually (lt_mem_nhds (by positivity : 0 < 2*p₀))
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  filter_upwards [H,hR,hre.eventually (lt_mem_nhds (show 0 < (p₀:ℂ).re from hp₀))] with q hh hr hpr
  have hm : 0 ≤ relativePoleMass q (B q) (p q) :=
    div_nonneg (intervalIntegral.integral_nonneg hr (fun _ _ => Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hg := pos_of_mul_pos_left hh hm
  refine ⟨hg,?_⟩
  simp only [pow_two,Complex.mul_im] at hg
  by_contra! hbad
  have hpr' : 0 < (p q).re := hpr
  nlinarith [mul_nonneg hpr'.le hbad]

end ABCFormal.PoschlSeries
