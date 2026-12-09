import ABCFormal.PoschlCavity
import ABCFormal.PoschlState
import ABCFormal.Action

/-! Threshold action on a fixed observation interval for a receding
Pöschl–Teller barrier. The Dirichlet wave is normalized with derivative one
at the wall. The height is q² and the crest is at B=log(c q). -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter MeasureTheory
open scoped Topology

/-- A compact comparison for a nonnegative barrier. Apply an integrating
factor to u+u' and use the regular boundary data. -/
theorem compact_regular_bounds {V u v : ℝ → ℝ} (hs : ABCFormal.DirichletZeroSolution V u v)
    (hV : ∀ x, 0 ≤ x → 0 ≤ V x) {R M : ℝ} (hM : 0 ≤ M)
    (hcap : ∀ x ∈ Icc 0 R, V x ≤ M) {x : ℝ} (hx : x ∈ Icc 0 R) :
    x ≤ u x ∧ u x ≤ Real.exp ((1+M)*R) := by
  obtain ⟨hl,hv⟩ := hs.lower_bounds hV x hx.1
  refine ⟨hl,?_⟩
  let K := 1+M
  let g := fun z => Real.exp (-K*z)*(u z+v z)
  let dg := fun z => Real.exp (-K*z)*(-K)*(u z+v z) +
    Real.exp (-K*z)*(v z+V z*u z)
  have he (z : ℝ) := ((hasDerivAt_id z).const_mul (-K)).exp
  have hG : ContinuousOn g (Icc 0 R) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hs.u_cont.add hs.v_cont).mono Icc_subset_Ici_self)
  have hd (z : ℝ) (hz : z ∈ Ico 0 R) : HasDerivWithinAt g (dg z) (Ici z) z := by
    simpa [g,dg] using (he z).hasDerivWithinAt.fun_mul ((hs.u_right z hz.1).fun_add (hs.v_right z hz.1))
  have hneg (z : ℝ) (hz : z ∈ Ico 0 R) : dg z ≤ 0 := by
    have h := hs.lower_bounds hV z hz.1
    have hu := hz.1.trans h.1
    have h1 := mul_nonneg (sub_nonneg.mpr (hcap z ⟨hz.1,hz.2.le⟩)) hu
    have h2 := mul_nonneg hM (zero_le_one.trans h.2)
    have hh : -K*(u z+v z)+(v z+V z*u z) ≤ 0 := by dsimp [K]; nlinarith
    calc
      dg z = Real.exp (-K*z)*(-K*(u z+v z)+(v z+V z*u z)) := by dsimp [dg]; ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hh
  have hg0 : g 0 ≤ 1 := by simp [g, hs.u_zero,hs.v_zero]
  have hgx := image_le_of_deriv_right_le_deriv_boundary hG hd (B:=fun _ => (1:ℝ))
    (B':=fun _=>0) hg0 continuousOn_const (fun z _ => hasDerivWithinAt_const ..) hneg hx
  change Real.exp (-K*x)*(u x+v x) ≤ 1 at hgx
  rw [neg_mul,Real.exp_neg, ← div_eq_inv_mul] at hgx
  have h1 := (div_le_one (Real.exp_pos (K*x))).mp hgx
  calc
    u x ≤ u x+v x := le_add_of_nonneg_right (zero_le_one.trans hv)
    _ ≤ Real.exp (K*x) := h1
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 (by dsimp [K]; positivity))

theorem cavity_potential_bound {c q x R : ℝ} (hc : 0 < c) (hq : 0 < q) (hx : x ≤ R) :
    q^2 / Real.cosh (x-Real.log (c*q))^2 ≤ (2*Real.exp R/c)^2 := by
  have hh : c*q / Real.exp x ≤ 2 * Real.cosh (x-Real.log (c*q)) := by
    rw [Real.cosh_eq, neg_sub,Real.exp_sub (Real.log (c*q)) x,Real.exp_log (mul_pos hc hq)]
    linarith [Real.exp_pos (x-Real.log (c*q))]
  have hh' := (div_le_iff₀ (Real.exp_pos x)).mp hh
  rw [← div_pow]
  apply pow_le_pow_left₀ (div_nonneg hq.le (Real.cosh_pos _).le)
  apply le_trans (b:=2*Real.exp x/c)
  · apply (div_le_div_iff₀ (Real.cosh_pos _) hc).mpr
    simpa only [mul_comm q c, mul_right_comm (2:ℝ)] using hh'
  · gcongr

theorem log_squeeze {F : ℝ → ℝ} {m M : ℝ} (hm : 0 < m)
    (hbound : ∀ᶠ q : ℝ in atTop, m ≤ F q ∧ F q ≤ M) :
    Tendsto (fun q : ℝ => Real.log (F q)/(Real.pi*q)) atTop (𝓝 0) := by
  have hs : Tendsto (fun q : ℝ => Real.pi*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x:=Real.log m)).div_atTop hs)
    ((tendsto_const_nhds (x:=Real.log M)).div_atTop hs)
  · filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with q hb hq
    exact div_le_div_of_nonneg_right (Real.log_le_log hm hb.1) (mul_pos Real.pi_pos hq).le
  · filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with q hb hq
    exact div_le_div_of_nonneg_right (Real.log_le_log (hm.trans_le hb.1) hb.2)
      (mul_pos Real.pi_pos hq).le

/-- The scalar factor multiplying the real absolute threshold density for
the convention exp(-itE). Its phase drops out of the envelope. -/
def innerCutConstant : ℝ := Real.sqrt Real.pi / (2*Real.pi)

/-- Regular solution integrated against a fixed preparation on the well side. -/
def innerOverlap (g B R : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ in (0)..R, (regularValue g B 0 x).re * ψ x

theorem innerOverlap_bounds {c q R : ℝ} (hc : 0 < c) (hq : 0 < q) (hR : 0 ≤ R)
    {ψ : ℝ → ℝ} (hC : ContinuousOn ψ (Icc 0 R)) (hψ : ∀ x ∈ Icc 0 R, 0 ≤ ψ x) :
    (∫ x : ℝ in (0)..R, x*ψ x) ≤ innerOverlap (q^2) (Real.log (c*q)) R ψ ∧
    innerOverlap (q^2) (Real.log (c*q)) R ψ ≤
      Real.exp ((1+(2*Real.exp R/c)^2)*R) * ∫ x : ℝ in (0)..R, ψ x := by
  let B := Real.log (c*q)
  let M := Real.exp ((1+(2*Real.exp R/c)^2)*R)
  obtain ⟨v,hu⟩ := regularValue_zero_real_IVP (sq_pos_of_pos hq) B
  have hbounds (x : ℝ) (hx : x ∈ Icc 0 R) :
      x ≤ (regularValue (q^2) B 0 x).re ∧ (regularValue (q^2) B 0 x).re ≤ M :=
    compact_regular_bounds hu (fun x _ => by positivity) (sq_nonneg (2*Real.exp R/c))
      (fun x hx => cavity_potential_bound hc hq hx.2) hx
  have huI : IntervalIntegrable (fun x => (regularValue (q^2) B 0 x).re*ψ x) volume 0 R :=
    ((hu.u_cont.mono Icc_subset_Ici_self).mul hC).intervalIntegrable_of_Icc hR
  have hxI : IntervalIntegrable (fun x => x*ψ x) volume 0 R :=
    (continuousOn_id.mul hC).intervalIntegrable_of_Icc hR
  have hcI : IntervalIntegrable (fun x => M*ψ x) volume 0 R :=
    (continuousOn_const.mul hC).intervalIntegrable_of_Icc hR
  constructor
  · exact intervalIntegral.integral_mono_on hR hxI huI fun x hx =>
      mul_le_mul_of_nonneg_right (hbounds x hx).1 (hψ x hx)
  · simpa only [innerOverlap, B, M, intervalIntegral.integral_const_mul] using
      intervalIntegral.integral_mono_on hR huI hcI (fun x hx =>
        mul_le_mul_of_nonneg_right (hbounds x hx).2 (hψ x hx))

/-- Scalar survival density of the same inner state at the source and detector. -/
def preparedZeroDensity (g B R : ℝ) (ψ : ℝ → ℝ) : ℂ :=
  ∫ x : ℝ in (0)..R, ∫ y : ℝ in (0)..R, (ψ x:ℂ)*densityFactor g B x y 0*(ψ y:ℂ)

theorem preparedZeroDensity_factor (g B R : ℝ) (ψ : ℝ → ℝ) :
    preparedZeroDensity g B R ψ =
      ((innerOverlap g B R ψ : ℂ)^2)/(rightJost g B 0 0)^2 := by
  let u := fun x => (regularValue g B 0 x).re * ψ x
  let d := (rightJost g B 0 0)^2
  have h (x y : ℝ) : (ψ x:ℂ)*densityFactor g B x y 0*(ψ y:ℂ) =
      ((u x:ℂ)/d)*(u y:ℂ) := by
    simp only [u,d,Complex.ofReal_mul,regularValue_zero_isReal,densityFactor,neg_zero]
    ring
  unfold preparedZeroDensity
  simp only [h,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  change (∫ x : ℝ in (0)..R, ((u x:ℂ)/d)*(innerOverlap g B R ψ : ℂ)) = _
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,intervalIntegral.integral_ofReal]
  change (innerOverlap g B R ψ : ℂ)/d*(innerOverlap g B R ψ : ℂ) = _
  ring

/-- Only a strictly positive first moment of the nonnegative preparation
on its fixed support is required. No hypothesis on its threshold overlap
as the height changes is used. -/
theorem fixed_preparation_cut_action {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R)
    {ψ : ℝ → ℝ} (hC : ContinuousOn ψ (Icc 0 R)) (hψ : ∀ x ∈ Icc 0 R, 0 ≤ ψ x)
    (hsource : 0 < ∫ x : ℝ in (0)..R, x*ψ x) :
    Tendsto (fun q : ℝ => Real.log (innerCutConstant *
      ‖preparedZeroDensity (q^2) (Real.log (c*q)) R ψ‖)/(Real.pi*q)) atTop (𝓝 (-2)) := by
  have hpre := log_squeeze hsource ((eventually_gt_atTop (0:ℝ)).mono
    (fun _ hq => innerOverlap_bounds hc hq hR hC hψ))
  have hs : Tendsto (fun q : ℝ => Real.pi*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  have hconst := (tendsto_const_nhds (x:=Real.log innerCutConstant)).div_atTop hs
  have h := (hconst.add (hpre.const_mul 2)).sub ((cavity_wall_log_limit hc).const_mul 2)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  let B := Real.log (c*q)
  have hj : rightJost (q^2) B 0 0 = (realProfile (q^2) (wallArgument B 0):ℂ) := by
    simp [rightJost,profile_zero_eq]
  have hJ := realProfile_pos (sq_nonneg q) B
  have ho : 0 < innerOverlap (q^2) B R ψ :=
    hsource.trans_le (innerOverlap_bounds hc hq hR hC hψ).1
  have hK : 0 < innerCutConstant := by unfold innerCutConstant; positivity
  change _ = Real.log (innerCutConstant*‖preparedZeroDensity (q^2) B R ψ‖)/(Real.pi*q)
  rw [preparedZeroDensity_factor, hj, norm_div, norm_pow, norm_pow, Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ho,abs_of_pos hJ,
    Real.log_mul hK.ne' (div_pos (sq_pos_of_pos ho) (sq_pos_of_pos hJ)).ne',
    Real.log_div (sq_pos_of_pos ho).ne' (sq_pos_of_pos hJ).ne',Real.log_pow,Real.log_pow]
  push_cast
  ring

/-- Fixed cavity and fixed preparation. The only remaining action input
is the half-line pole width; a subexponential projected pole weight suffices. -/
theorem fixed_preparation_envelope {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R)
    {ψ : ℝ → ℝ} (hC : ContinuousOn ψ (Icc 0 R)) (hψ : ∀ x ∈ Icc 0 R, 0 ≤ ψ x)
    (hsource : 0 < ∫ x : ℝ in (0)..R, x*ψ x)
    {a γ : ℝ → ℝ} (ha : ∀ᶠ q in atTop, 0 < a q)
    (hweight : Tendsto (fun q : ℝ => Real.log (a q)/(Real.pi*q)) atTop (𝓝 0))
    (hwidth : Tendsto (fun q : ℝ => Real.log (1/γ q)/(Real.pi*q)) atTop (𝓝 2)) :
    Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (a q)
      (innerCutConstant * ‖preparedZeroDensity (q^2) (Real.log (c*q)) R ψ‖) (γ q))/(Real.pi*q))
      atTop (𝓝 10) := by
  have hs : Tendsto (fun q : ℝ => Real.pi*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  apply (Action.coefficient_ten_iff hs hwidth).2
  have h := hweight.sub (fixed_preparation_cut_action hc hR hC hψ hsource)
  norm_num at h
  apply h.congr'
  filter_upwards [ha,eventually_gt_atTop (0:ℝ)] with q haq hq
  let B := Real.log (c*q)
  have hO := hsource.trans_le (innerOverlap_bounds hc hq hR hC hψ).1
  have hZ : preparedZeroDensity (q^2) B R ψ ≠ 0 := by
    rw [preparedZeroDensity_factor]
    exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hO.ne'))
      (pow_ne_zero 2 (rightJost_zero_ne (sq_nonneg q) B 0))
  change _ = Real.log (a q/(innerCutConstant*‖preparedZeroDensity (q^2) B R ψ‖))/(Real.pi*q)
  rw [Real.log_div haq.ne' (mul_ne_zero (by unfold innerCutConstant; positivity) (norm_ne_zero_iff.mpr hZ))]
  ring

end ABCFormal.PoschlSeries
