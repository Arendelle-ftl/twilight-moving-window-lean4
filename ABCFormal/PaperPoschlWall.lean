import ABCFormal.PoschlGroundPole
import ABCFormal.Square
import ABCFormal.PaperGaussLimit

/-! The reflected zero-energy Wronskian determines the absolute factor in the
wall normalization, including its numerical constant. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Real
open scoped Topology

private def gaussPower (b : ℕ → ℝ) (t : ℝ) := ∑' n, b n*t^n

private theorem power_zero_limit {b : ℕ → ℝ} {A : ℝ} (hb : Tendsto b atTop (𝓝 A)) :
    ContinuousAt (gaussPower b) 0 := by
  obtain ⟨M,hM⟩ := hb.norm.bddAbove_range
  have h0 : 0 ≤ M := (norm_nonneg (b 0)).trans (hM (Set.mem_range_self 0))
  have hc : ContinuousOn (gaussPower b) {w : ℝ | ‖w‖ ≤ 1/2} := by
    apply continuousOn_tsum (u := fun n : ℕ => M*(1/2 : ℝ)^n)
    · intro n; exact continuousOn_const.mul (continuousOn_id.pow _)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
    · intro n w hw
      rw [norm_mul,norm_pow]
      exact mul_le_mul (hM (Set.mem_range_self n)) (pow_le_pow_left₀ (norm_nonneg w) hw n)
        (by positivity) h0
  exact hc.continuousAt (continuous_norm.continuousAt.eventually_le_const (by norm_num))

private lemma real_moment_shift {g w : ℝ} (hg : 0≤g) (hw : 0≤w) (hw1 : w<1) :
    moment 1 g 0 (w:ℂ) =
      ↑(w * gaussPower (fun n : ℕ => ((n:ℝ)+1)*realCoeff g (n+1)) w) := by
  have hW : ‖(w:ℂ)‖<1 := by simpa [Complex.norm_real,Real.norm_of_nonneg hw]
  have hs := terms_summable hg (p:=0) (by norm_num) hW 1
  rw [moment,hs.tsum_eq_zero_add]
  simp only [term, Nat.cast_zero, pow_one, zero_mul,zero_add,coeff_at_zero,Nat.cast_succ]
  rw [gaussPower,Complex.ofReal_mul,Complex.ofReal_tsum,←tsum_mul_left]
  apply tsum_congr
  intro n
  push_cast
  rw [pow_succ]
  ring

private lemma slope_zero_real (q x : ℝ) :
    rightJostSlope (q^2) 0 0 x =
      ↑(2*(wallArgument 0 x-1)*wallArgument 0 x*
        gaussPower (fun n : ℕ => ((n:ℝ)+1)*realCoeff (q^2) (n+1)) (wallArgument 0 x)) := by
  change Complex.exp (Complex.I*0*x) *
      (Complex.I*0 * moment 0 (q^2) 0 (wallArgument 0 x) +
        (2*((wallArgument 0 x:ℂ)-1))*moment 1 (q^2) 0 (wallArgument 0 x)) = _
  rw [real_moment_shift (sq_nonneg _) (wallArgument_mem 0 x).1.le (wallArgument_mem 0 x).2]
  push_cast
  simp
  ring

private theorem reflected_argument (x : ℝ) : wallArgument 0 (-x) = 1-wallArgument 0 x := by
  simp only [wallArgument,sub_zero,mul_neg,Real.exp_neg]
  have hpos := Real.exp_pos (2*x)
  field_simp; ring

/-- Computes the crest Wronskian from the Abel limits of the zero-energy
series and its shifted derivative at the far end of the Gauss interval. -/
theorem crest_wronskian_of_abel {q A : ℝ}
    (hshift : Tendsto (fun n : ℕ => ((n:ℝ)+1)*realCoeff (q^2) (n+1)) atTop (𝓝 A))
    (hweighted : Tendsto (fun t => (1-t)*gaussPower
      (fun n : ℕ => ((n:ℝ)+1)*realCoeff (q^2) (n+1)) t) (𝓝[<] (1:ℝ)) (𝓝 A))
    (hunweighted : Tendsto (fun t => (1-t)*realProfile (q^2) t)
      (𝓝[<] (1:ℝ)) (𝓝 0)) :
    wronskian (q^2) 0 0 = (2*A:ℝ) := by
  let w := wallArgument 0
  let t := fun x => 1-w x
  let H := gaussPower (fun n : ℕ => ((n:ℝ)+1)*realCoeff (q^2) (n+1))
  let Z := realProfile (q^2)
  have hw : Tendsto w atTop (𝓝 0) := wallArgument_atTop 0
  have ht : Tendsto t atTop (𝓝 (1:ℝ)) := by simpa [t] using hw.const_sub 1
  have ht' : Tendsto t atTop (𝓝[<] (1:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall (fun x => show 1-wallArgument 0 x < 1 by linarith [(wallArgument_mem 0 x).1])⟩
  have hZw : Tendsto (fun x => Z (w x)) atTop (𝓝 1) := by
    have h := (rightJost_normalized_atTop (sq_nonneg q) (p:=0) (by norm_num) 0)
    have hh := (Complex.continuous_re.tendsto _).comp h
    simpa [rightJost,profile_zero_eq,Z,w,Function.comp_def] using hh
  have hHw := (power_zero_limit hshift).tendsto.comp hw
  have hh := (((hZw.mul ht).mul (hweighted.comp ht')).add
    ((ht.mul hHw).mul (hunweighted.comp ht'))).const_mul 2
  simp only [one_mul,mul_zero,add_zero] at hh
  have hconst : Tendsto (fun _ : ℝ => (wronskian (q^2) 0 0).re) atTop (𝓝 (2*A)) := by
    apply hh.congr'
    apply Eventually.of_forall
    intro x
    have e := congrArg Complex.re (wronskian_at_position (sq_nonneg q) (p:=0) (by norm_num) 0 x)
    simp only [mul_zero,zero_sub,slope_zero_real,rightJost,zero_mul,Complex.exp_zero,
      one_mul,profile_zero_eq,←Complex.ofReal_neg,←Complex.ofReal_mul,
      ←Complex.ofReal_sub,Complex.ofReal_re,reflected_argument] at e
    rw [←e]
    dsimp [Z,t,w,Function.comp_def]
    ring
  have hreal : ((wronskian (q^2) 0 0).re : ℂ) = wronskian (q^2) 0 0 := by
    have e := wronskian_at_position (sq_nonneg q) (p:=0) (by norm_num) 0 0
    rw [← e]
    simp [rightJost,slope_zero_real,profile_zero_eq,Complex.mul_im]
  exact hreal.symm.trans (congrArg Complex.ofReal (tendsto_nhds_unique tendsto_const_nhds hconst))

/-- Spectral parameter in the conventional gamma-function normalization. -/
def muParameter (q : ℝ) := Real.sqrt (q^2-1/4)

/-- The determinant with the explicit exponential normalization of Lemma 8.3. -/
def gammaWall (c q : ℝ) (k : ℂ) :=
  4*(Real.pi:ℂ)*Complex.I*k * Complex.exp (-2*Complex.I*k*(Real.log (muParameter q):ℂ)) *
    (Real.exp (-(Real.pi*muParameter q)) : ℂ)*rightJost (q^2) (Real.log (c*q)) k 0

private lemma mu_ratio :
    Tendsto (fun q => muParameter q/q) atTop (𝓝 1) := by
  have hs := (tendsto_const_nhds (x:=-(1/4:ℝ))).div_atTop
    (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0) : Tendsto (fun q:ℝ => q^2) atTop atTop)
  simpa [muParameter,sub_eq_add_neg] using Square.high_momentum_ratio (fun _ => -(1/4:ℝ)) hs

private lemma mu_top : Tendsto muParameter atTop atTop := by
  apply (Tendsto.pos_mul_atTop zero_lt_one mu_ratio tendsto_id).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  exact div_mul_cancel₀ _ hq.ne'

private lemma reduced_cosh_limit :
    Tendsto (fun q => 2*Real.cosh (π*muParameter q)*Real.exp (-(π*muParameter q)))
      atTop (𝓝 1) := by
  have hl := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (mu_top.const_mul_atTop pi_pos))
  have hh := (hl.mul hl).const_add 1
  simp only [mul_zero,add_zero] at hh
  apply hh.congr
  intro q
  change 1 + Real.exp (-(π*muParameter q)) * Real.exp (-(π*muParameter q)) = _
  rw [Real.cosh_eq,Real.exp_neg]
  have hne := Real.exp_ne_zero (π*muParameter q)
  field_simp

private lemma crest_product {q : ℝ} (hq : 0<q) :
    wronskian (q^2) 0 0 =
      -2*(q:ℂ)*(realProfile (q^2) (1/2):ℂ)^2*crestSlopeScaled q 0 := by
  have hu := (crest_unscale q (0:ℝ) hq 0).2
  have hw := wronskian_at_position (sq_nonneg q) (p:=0) (by norm_num) 0 0
  have he : wallArgument 0 0=1/2 := by norm_num [wallArgument]
  simp only [zero_mul,sub_zero,Complex.exp_zero,one_mul,mul_zero] at hu hw
  rw [←hw,hu,rightJost,he]
  simp only [mul_zero,zero_mul,Complex.exp_zero,one_mul,profile_zero_eq]
  ring

/-- Converts the exact zero-energy Wronskian to the multiplicative scalar
which compares the two normalizations. -/
theorem crest_absolute_of_wronskian
    (h : ∀ᶠ q : ℝ in atTop, wronskian (q^2) 0 0 =
      ↑(2*(Real.cosh (π*muParameter q)/π))) :
    Tendsto (fun q => 2*π*q*(realProfile (q^2) (1/2))^2*exp (-(π*muParameter q)))
      atTop (𝓝 1) := by
  have hs := crestSlope_gamma (P:=fun _ => (0:ℂ)) (p:=0) (by norm_num) tendsto_const_nhds
  simp only [mul_zero,sub_zero,Complex.Gamma_one] at hs
  have hr := ((Complex.continuous_re.tendsto _).comp hs).neg
  simp only [Complex.neg_re,Complex.one_re,neg_neg] at hr
  have hh := reduced_cosh_limit.div hr one_ne_zero
  simp only [div_one] at hh
  apply hh.congr'
  filter_upwards [h,hr.eventually_ne one_ne_zero,eventually_gt_atTop (0:ℝ)] with q hW hn hq
  have hp := congrArg Complex.re ((crest_product hq).symm.trans hW)
  simp only [←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_neg,
    ←Complex.ofReal_ofNat,Complex.re_ofReal_mul,Complex.ofReal_re] at hp
  change -(crestSlopeScaled q 0).re ≠ 0 at hn
  change 2*cosh (π*muParameter q)*exp (-(π*muParameter q))/(-(crestSlopeScaled q 0).re) = _
  apply (div_eq_iff hn).mpr
  have he : (-(2:ℝ)*q*realProfile (q^2) (1/2)^2)*(crestSlopeScaled q 0).re =
      2*(Real.cosh (π*muParameter q)/π) := hp
  field_simp [pi_ne_zero] at he
  rw [← he]
  ring

private lemma gammaWall_factor {c q : ℝ} (hq : 0<q) (k : ℂ) :
    gammaWall c q k =
      ((2*π*q*(realProfile (q^2) (1/2))^2*exp (-(π*muParameter q)) : ℝ) : ℂ) *
      Complex.exp (2*Complex.I*k*((log q-log (muParameter q):ℝ):ℂ))*finiteWall c q k := by
  have hZ := crest_norm_ne q
  have hQ : (q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hq.ne'
  unfold gammaWall finiteWall
  push_cast
  rw [show 2*Complex.I*k*((log q:ℂ)-(log (muParameter q):ℂ)) =
      -2*Complex.I*k*(log (muParameter q):ℂ)+2*Complex.I*k*(log q:ℂ) by ring,
    Complex.exp_add]
  field_simp [hZ,hQ,Complex.exp_ne_zero]; ring

theorem gammaWall_limit_of_wronskian {c : ℝ} (hc : 0<c)
    (h : ∀ᶠ q : ℝ in atTop, wronskian (q^2) 0 0 =
      ↑(2*(Real.cosh (π*muParameter q)/π))) :
    TendstoLocallyUniformlyOn (gammaWall c) (secularLimit c) atTop (Metric.ball 0 (1/2:ℝ)) := by
  apply ABCFormal.pathwise_locallyUniform' Metric.isOpen_ball
  intro p hp P hP
  have hp' : ‖p‖<1/2 := by simpa using hp
  have hratio : Tendsto (fun q => q/muParameter q) atTop (𝓝 1) := by
    simpa [inv_div] using mu_ratio.inv₀ one_ne_zero
  have hlog : Tendsto (fun q => log q-log (muParameter q)) atTop (𝓝 0) := by
    have ht := (Real.continuousAt_log (x:=1) one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ), mu_top.eventually_gt_atTop 0] with q hq hm
    exact Real.log_div hq.ne' hm.ne'
  have hlog' := (Complex.continuous_ofReal.tendsto _).comp hlog
  have hfac := Complex.continuous_exp.continuousAt.tendsto.comp ((hP.const_mul (2*Complex.I)).mul hlog')
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero] at hfac
  have hscalar := (Complex.continuous_ofReal.tendsto _).comp (crest_absolute_of_wronskian h)
  have result := (hscalar.mul hfac).mul (physical_wall_path_limit hc hp' hP)
  simp only [Complex.ofReal_one,one_mul] at result
  apply result.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  exact (gammaWall_factor hq (P q)).symm

theorem crest_wronskian_exact {q : ℝ} (hq : 1/2<q) :
    wronskian (q^2) 0 0 = ↑(2*(cosh (π*muParameter q)/π)) := by
  have h := threshold_coeff_limit hq
  have hs : Tendsto (fun n : ℕ => ((n:ℝ)+1)*realCoeff (q^2) (n+1)) atTop
      (𝓝 (cosh (π*muParameter q)/π)) := by
    simpa [Function.comp_def,muParameter] using h.comp (tendsto_add_atTop_nat 1)
  have hz : Tendsto (realCoeff (q^2)) atTop (𝓝 0) := by
    apply (h.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')
  exact crest_wronskian_of_abel hs (abel_mean_limit hs) (abel_mean_limit hz)

/-- The explicitly normalized wall determinant has the locally uniform
limit of Lemma 8.3, including at zero and at the selected limiting pole. -/
theorem gammaWall_local_limit {c : ℝ} (hc : 0<c) :
    TendstoLocallyUniformlyOn (gammaWall c) (secularLimit c)
      atTop (Metric.ball 0 (1/2:ℝ)) :=
  gammaWall_limit_of_wronskian hc ((eventually_gt_atTop (1/2:ℝ)).mono fun _ hq =>
    crest_wronskian_exact hq)

theorem gammaWall_zero {q c : ℝ} {k : ℂ} (hk : k≠0) :
    gammaWall c q k=0 ↔ rightJost (q^2) (Real.log (c*q)) k 0=0 := by
  simp [gammaWall,hk,Complex.I_ne_zero,Real.pi_ne_zero,Complex.exp_ne_zero]

theorem gammaWall_analytic (q c : ℝ) {k : ℂ} (hk : ‖k‖<1/2) :
    AnalyticAt ℂ (gammaWall c q) k := by
  apply AnalyticAt.mul _ (rightJost_analytic_at (sq_nonneg q) _ _ hk)
  apply AnalyticAt.mul _ analyticAt_const
  apply AnalyticAt.mul (analyticAt_const.mul analyticAt_id)
  exact (Complex.differentiable_exp.analyticAt _).comp
    ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)

end ABCFormal.PoschlSeries
