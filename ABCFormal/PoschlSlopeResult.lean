import ABCFormal.PoschlMassResult
import ABCFormal.PoschlResidue
import ABCFormal.PoleSlope
import ABCFormal.PoschlCauchy

/-! At a true thin-width pole the spatial and momentum derivatives of the
Dirichlet wall value each carry one action. The ratio occurring in the
half-line Green residue consequently has zero action. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Real Twilight
open scoped Topology

private theorem wall_taylor {F D : ℂ → ℂ} {z t : ℂ} {r U : ℝ}
    (hz : ‖z‖ ≤ r) (ht : ‖t‖ ≤ r) (hU : 0 ≤ U) (hzero : F z = 0)
    (hF : ∀ w : ℂ, ‖w‖ ≤ r → AnalyticAt ℂ F w)
    (hD : ∀ w : ℂ, ‖w‖ ≤ r → AnalyticAt ℂ D w)
    (hB : ∀ w : ℂ, ‖w‖ ≤ r →
      ‖deriv F w‖ ≤ U ∧ ‖deriv D w‖ ≤ U ∧ ‖deriv (deriv F) w‖ ≤ U) :
    ‖F t‖ ≤ ‖t-z‖*U ∧ ‖D t‖ ≤ ‖D z‖+‖t-z‖*U ∧
    ‖F t‖ ≤ ‖t-z‖*‖deriv F z‖ + ‖t-z‖^2*U := by
  let s := Metric.closedBall (0:ℂ) r ∩ Metric.closedBall z ‖t-z‖
  have hconv : Convex ℝ s := (convex_closedBall (0:ℂ) r).inter (convex_closedBall z ‖t-z‖)
  have hnorm (w : ℂ) (hw : w ∈ s) : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall] using hw.1
  have hloc (w : ℂ) (hw : w ∈ s) : ‖w-z‖ ≤ ‖t-z‖ := by simpa [Metric.mem_closedBall,dist_eq_norm] using hw.2
  have hz' : z ∈ s := ⟨by simpa [Metric.mem_closedBall] using hz,by simp [Metric.mem_closedBall]⟩
  have ht' : t ∈ s := ⟨by simpa [Metric.mem_closedBall] using ht,by simp [Metric.mem_closedBall,dist_eq_norm]⟩
  have hF₁ := hconv.norm_image_sub_le_of_norm_deriv_le (fun w hw => (hF w (hnorm w hw)).differentiableAt)
    (fun w hw => (hB w (hnorm w hw)).1) hz' ht'
  have hD₁ := hconv.norm_image_sub_le_of_norm_deriv_le (fun w hw => (hD w (hnorm w hw)).differentiableAt)
    (fun w hw => (hB w (hnorm w hw)).2.1) hz' ht'
  have hF₂ (w : ℂ) (hw : w ∈ s) : ‖deriv F w - deriv F z‖ ≤ U*‖t-z‖ :=
    (hconv.norm_image_sub_le_of_norm_deriv_le (fun v hv => (hF v (hnorm v hv)).deriv.differentiableAt)
      (fun v hv => (hB v (hnorm v hv)).2.2) hz' hw).trans (mul_le_mul_of_nonneg_left (hloc w hw) hU)
  let H := fun w : ℂ => F w - deriv F z*(w-z)
  have hH (w : ℂ) (hw : w ∈ s) : HasDerivAt H (deriv F w - deriv F z) w := by
    simpa [H] using ((hF w (hnorm w hw)).differentiableAt.hasDerivAt.fun_sub
      (((hasDerivAt_id w).sub_const z).const_mul (deriv F z)))
  have hT := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hH w hw).hasDerivWithinAt) hF₂ hz' ht'
  simp only [H,hzero,sub_self,mul_zero,sub_zero] at hT hF₁
  have hDnorm := norm_sub_norm_le (D t) (D z)
  have hFnorm := norm_sub_norm_le (F t) (deriv F z*(t-z))
  rw [norm_mul] at hFnorm
  refine ⟨by simpa only [mul_comm] using hF₁,by linarith [mul_comm U ‖t-z‖],?_⟩
  calc
    _ ≤ ‖deriv F z‖*‖t-z‖ + U*‖t-z‖*‖t-z‖ := by linarith
    _ = _ := by ring

private theorem imaginary_distance (z : ℂ) : ‖(z.re:ℂ)-z‖ = |z.im| := by
  rw [show (z.re:ℂ)-z = -((z.im:ℂ)*Complex.I) by apply Complex.ext <;> simp]
  simp only [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]

theorem cavity_pole_im_action {p : ℝ → ℂ} {p₀ c : ℝ} (hc : 0 < c)
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (Real.log (c*q)) (p q) 0 = 0) :
    Tendsto (fun q : ℝ => Real.log |(p q).im|/(Real.pi*q)) atTop (𝓝 (-2)) ∧
      ∀ᶠ q in atTop, 0 < |(p q).im| := by
  have hp : ‖(p₀:ℂ)‖ < 1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀] using hp₁
  have hR : ∀ᶠ q : ℝ in atTop, 0 ≤ outerRadius q (Real.log (c*q)) := by
    filter_upwards [(tendsto_id.const_mul_atTop hc).eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with q h1 h2
    exact add_nonneg (Real.log_nonneg h1) (mul_nonneg (by norm_num) (Real.log_nonneg h2))
  have hlower := eventual_lower_halfplane hp₀ hlim hp _ hzero hR
  have hw := cavity_pole_width_action hc hp₀ hp₁ hlim hzero
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  have hS : Tendsto (fun q : ℝ => Real.pi*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  have hpos : 0 < 4*(p₀:ℂ).re := by change 0<4*p₀; positivity
  have hlog := Action.log_over_scale_of_pos_limit hpos (hre.const_mul 4) hS
  refine ⟨?_,hlower.mono (fun q h => abs_pos.mpr h.2.ne)⟩
  have h := hw.neg.sub hlog
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hlower,hre.eventually (lt_mem_nhds (show 0<(p₀:ℂ).re from hp₀))] with q hq hpr
  have hr : 0 < 4*(p q).re := by change 0 < (p q).re at hpr; linarith
  have hγ : -2*((p q)^2).im = (4*(p q).re)*|(p q).im| := by
    rw [pow_two,Complex.mul_im,abs_of_neg hq.2];ring
  simp only [Function.comp_apply,hγ,one_div,Real.log_inv,
    Real.log_mul hr.ne' (abs_pos.mpr hq.2.ne).ne']
  ring

private theorem flux_bound {g p : ℝ} (hg : 0 ≤ g) (hp : ‖(p:ℂ)‖ ≤ 1/2) (B : ℝ) :
    p ≤ ‖rightJost g B p 0‖ * ‖rightJostSlope g B p 0‖ := by
  calc
    _ = spatialCurrent (rightJost g B p 0) (rightJostSlope g B p 0) := (real_momentum_current hg hp B 0).symm
    _ ≤ _ := (Complex.im_le_norm _).trans_eq (by rw [norm_mul,norm_star])

private theorem cauchy_cap_action {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ => Real.log (c*q^4*Real.exp (Real.pi*q))/(Real.pi*q)) atTop (𝓝 1) := by
  have hS : Tendsto (fun q : ℝ => Real.pi*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  have hlog : Tendsto (fun q : ℝ => Real.log q/q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have H := (((tendsto_const_nhds (x:=Real.log c)).div_atTop hS).add (hlog.const_mul (4/Real.pi))).add_const 1
  simp only [mul_zero,zero_add] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  rw [Real.log_mul (mul_pos hc (pow_pos hq _)).ne' (Real.exp_ne_zero _),Real.log_exp,
    Real.log_mul hc.ne' (pow_pos hq _).ne',Real.log_pow]
  field_simp [Real.pi_ne_zero,hq.ne']; norm_num; ring

/-- Actual spatial and momentum derivatives on the same outgoing branch.
The square-well flux analogy is not needed: real-energy Jost current, the
complex Taylor estimate and the physical pole width supply all inputs. -/
theorem cavity_pole_slope_actions {p : ℝ → ℂ} {p₀ c : ℝ} (hc : 0 < c)
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (Real.log (c*q)) (p q) 0 = 0) :
    Tendsto (fun q : ℝ => Real.log ‖wallSlope q c (p q)‖/(Real.pi*q)) atTop (𝓝 1) ∧
    Tendsto (fun q : ℝ => Real.log ‖deriv (wallValue q c) (p q)‖/(Real.pi*q)) atTop (𝓝 1) ∧
    (∀ᶠ q in atTop, 0 < ‖wallSlope q c (p q)‖ ∧ 0 < ‖deriv (wallValue q c) (p q)‖) := by
  obtain ⟨r,hr₀,hr₁⟩ := exists_between hp₁
  obtain ⟨C,hC,hbound⟩ := wall_cauchy_bundle hc hr₁
  let rpart := fun q => ((p q).re:ℂ)
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  obtain ⟨hcost,hpos⟩ := cavity_pole_im_action hc hp₀ hp₁ hlim hzero
  have hpn : ‖(p₀:ℂ)‖ < r := by simpa only [Complex.norm_real, Real.norm_eq_abs,abs_of_pos hp₀]
  refine PoleSlope.derivative_actions (m:=p₀/2)
    (f:=fun q => ‖wallValue q c (rpart q)‖) (dr:=fun q => ‖wallSlope q c (rpart q)‖)
    (by positivity) (tendsto_id.const_mul_atTop Real.pi_pos) hcost (cauchy_cap_action hC) ?_
  filter_upwards [hpos,hzero,hlim.norm.eventually (gt_mem_nhds hpn),eventually_ge_atTop (1:ℝ),
    hre.eventually (lt_mem_nhds (show p₀/2 < (p₀:ℂ).re by change _<p₀; linarith))] with q hδ hz hpq hq hreal
  have hreal' : ‖rpart q‖ ≤ r := by
    simp only [rpart,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (p q)).trans hpq.le
  let U := C*q^4*Real.exp (Real.pi*q)
  have hU : 0 < U := by dsimp [U]; positivity
  have hT := wall_taylor (F:=wallValue q c) (D:=wallSlope q c) hpq.le hreal' hU.le hz
    (fun z h => wallValue_analytic q c (h.trans_lt hr₁))
    (fun z h => wallSlope_analytic q c (h.trans_lt hr₁)) (fun z h => (hbound q hq z h).2.2)
  rw [show ‖rpart q-p q‖ = |(p q).im| from imaginary_distance (p q)] at hT
  have hf := flux_bound (sq_nonneg q) (hreal'.trans hr₁.le) (Real.log (c*q))
  refine ⟨hδ,hU,norm_nonneg _,norm_nonneg _,le_trans hreal.le hf,(hbound q hq _ hreal').2.1,
    hT.1,hT.2.1,hT.2.2,(hbound q hq _ hpq.le).2.1,(hbound q hq _ hpq.le).2.2.1⟩

/-- The signed Green residue normalization -2p f'(0)/∂p f(0)
introduces zero action at each such true pole. The pole is eventually simple. -/
theorem cavity_pole_factor_action {p : ℝ → ℂ} {p₀ c : ℝ} (hc : 0 < c)
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (Real.log (c*q)) (p q) 0 = 0) :
    Tendsto (fun q : ℝ => Real.log ‖poleFactor (q^2) (Real.log (c*q)) (p q)‖/(Real.pi*q))
      atTop (𝓝 0) ∧
    (∀ᶠ q in atTop, poleFactor (q^2) (Real.log (c*q)) (p q) ≠ 0 ∧
      deriv (wallValue q c) (p q) ≠ 0) := by
  obtain ⟨hD,hF,hne⟩ := cavity_pole_slope_actions hc hp₀ hp₁ hlim hzero
  have hp : 0 < ‖(2:ℂ)*(p₀:ℂ)‖ := norm_pos_iff.mpr
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hp₀.ne'))
  have hpn := (hlim.const_mul 2).norm
  have hS : Tendsto (fun q : ℝ => Real.pi*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  have hlog := Action.log_over_scale_of_pos_limit hp hpn hS
  constructor
  · have h := (hlog.add hD).sub hF
    rw [zero_add,sub_self] at h
    apply h.congr'
    filter_upwards [hne,hpn.eventually (lt_mem_nhds hp)] with q hn hq
    unfold poleFactor
    rw [norm_div,norm_mul (-(2*p q)) _,norm_neg]
    change _ = Real.log (‖2*p q‖*‖wallSlope q c (p q)‖ / ‖deriv (wallValue q c) (p q)‖)/(Real.pi*q)
    rw [Real.log_div (mul_pos hq hn.1).ne' hn.2.ne',Real.log_mul hq.ne' hn.1.ne',sub_div,add_div]
  · filter_upwards [hne,hpn.eventually (lt_mem_nhds hp)] with q hn hq
    exact ⟨div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (norm_pos_iff.mp hq)) (norm_pos_iff.mp hn.1))
      (norm_pos_iff.mp hn.2),norm_pos_iff.mp hn.2⟩

end ABCFormal.PoschlSeries
