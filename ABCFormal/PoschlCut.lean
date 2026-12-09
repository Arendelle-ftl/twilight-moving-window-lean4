import ABCFormal.PoschlSeries
import ABCFormal.Threshold

/-! The local vertical integral of the explicit two-Jost-solution expression.
Here x and y are fixed strictly interior points. Reflection about the crest
supplies the second solution. The Wronskian is evaluated at the crest; the
spectral density below is the explicit formula, not a definition of evolution. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set
open scoped Topology

def rightJost (g B : ℝ) (p : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * p * x) * profile g p (wallArgument B x)

def crestDerivativeSeries (g : ℝ) (p : ℂ) : ℂ :=
  ∑' n : ℕ, coeff g p (n+1) * ((n:ℂ)+1) * (1/2 : ℂ)^n

theorem crest_major_summable (M : ℝ) :
    Summable (fun n : ℕ => M * (((n:ℝ)+1) * (1/2 : ℝ)^n)) := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1
    (r:=1/2) (by norm_num)
  have h2 := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  refine Summable.mul_left M ?_
  simpa [add_mul] using h1.add h2

theorem crest_term_bound {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    {M : ℝ} (hM : ∀ n, major g n ≤ M) (n : ℕ) :
    ‖coeff g p (n+1) * ((n:ℂ)+1) * (1/2:ℂ)^n‖ ≤ M * (((n:ℝ)+1) * (1/2:ℝ)^n) := by
  have hn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by norm_cast
  rw [norm_mul, norm_mul, norm_pow, hn, mul_assoc]
  norm_num
  exact mul_le_mul_of_nonneg_right ((coeff_bound hg hp _).trans (hM _)) (by positivity)

theorem crestDerivative_continuousOn {g : ℝ} (hg : 0 ≤ g) :
    ContinuousOn (crestDerivativeSeries g) {p | ‖p‖ ≤ 1/2} := by
  obtain ⟨M,hM⟩ := major_bounded hg
  exact continuousOn_tsum (fun n => ((coeff_continuous g (n+1)).mul continuousOn_const).mul
    continuousOn_const) (crest_major_summable M) (fun n _ hp => crest_term_bound hg hp hM n)

theorem crestDerivative_zero_ne {g : ℝ} (hg : 0 < g) : crestDerivativeSeries g 0 ≠ 0 := by
  obtain ⟨M,hM⟩ := major_bounded hg.le
  have hc : Summable (fun n:ℕ => coeff g 0 (n+1) * ((n:ℂ)+1) * (1/2:ℂ)^n) :=
    Summable.of_norm_bounded (crest_major_summable M) (crest_term_bound hg.le (by norm_num) hM)
  have hreal : (fun n : ℕ => coeff g 0 (n+1) * ((n:ℂ)+1) * (1/2:ℂ)^n) =
      fun n : ℕ => ((realCoeff g (n+1) * ((n:ℝ)+1) * (1/2:ℝ)^n : ℝ) : ℂ) := by
    funext n
    simp [coeff_at_zero]
  rw [hreal] at hc
  have hr : Summable (fun n:ℕ => realCoeff g (n+1) * ((n:ℝ)+1) * (1/2:ℝ)^n) := Complex.summable_ofReal.mp hc
  have hp : 0 < ∑' n:ℕ, realCoeff g (n+1) * ((n:ℝ)+1) * (1/2:ℝ)^n := by
    exact hr.tsum_pos (fun n => mul_nonneg (mul_nonneg (realCoeff_nonneg hg.le _) (by positivity)) (by positivity)) 0 (by simpa [realCoeff, numerator] using hg)
  unfold crestDerivativeSeries
  rw [hreal, ← Complex.ofReal_tsum]
  exact_mod_cast hp.ne'

def wronskian (g B : ℝ) (p : ℂ) : ℂ :=
  -2 * rightJost g B p B * Complex.exp (Complex.I*p*B) *
    (Complex.I*p*profile g p (1/2) - crestDerivativeSeries g p/2)

def dirichletNumerator (g B : ℝ) (p : ℂ) (x : ℝ) : ℂ :=
  rightJost g B p 0 * rightJost g B p (2*B-x) -
    rightJost g B p (2*B) * rightJost g B p x

def regularValue (g B : ℝ) (p : ℂ) (x : ℝ) : ℂ :=
  dirichletNumerator g B p x / wronskian g B p

theorem rightJost_zero_ne {g : ℝ} (hg : 0 ≤ g) (B x : ℝ) : rightJost g B 0 x ≠ 0 := by
  simp only [rightJost, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  intro h
  have hl := profile_zero_ge_one hg (wallArgument_mem B x).1.le (wallArgument_mem B x).2
  rw [h, Complex.zero_re] at hl; linarith

theorem wronskian_zero_ne {g : ℝ} (hg : 0 < g) (B : ℝ) : wronskian g B 0 ≠ 0 := by
  simp [wronskian, rightJost_zero_ne hg.le, crestDerivative_zero_ne hg]

theorem dirichletNumerator_zero_ne {g x : ℝ} (hg : 0 < g) (B : ℝ) (hx : 0 < x) :
    dirichletNumerator g B 0 x ≠ 0 := by
  let R := fun t => realProfile g (wallArgument B t)
  have hpos (t : ℝ) : 0 < R t := by
    have h := profile_zero_ge_one hg.le (wallArgument_mem B t).1.le (wallArgument_mem B t).2
    rw [profile_zero_eq, Complex.ofReal_re] at h
    exact lt_of_lt_of_le zero_lt_one h
  have ha : StrictAnti R := by
    intro a b hab
    exact realProfile_strictMono hg ⟨(wallArgument_mem B b).1.le,(wallArgument_mem B b).2⟩
      ⟨(wallArgument_mem B a).1.le,(wallArgument_mem B a).2⟩ (wallArgument_strictAnti B hab)
  have hlt : R (2*B) * R x < R 0 * R (2*B-x) := by
    rw [mul_comm (R (2*B)) (R x)]
    exact (mul_lt_mul_of_pos_right (ha hx) (hpos _)).trans_le
      (mul_le_mul_of_nonneg_left (ha (by linarith : 2*B-x < 2*B)).le (hpos _).le)
  have hval (t : ℝ) : rightJost g B 0 t = (R t : ℂ) := by simp [rightJost,R,profile_zero_eq]
  simp only [dirichletNumerator, hval]
  exact_mod_cast (sub_pos.mpr hlt).ne'

def densityFactor (g B x y : ℝ) (p : ℂ) : ℂ :=
  regularValue g B p x * regularValue g B p y /
    (rightJost g B p 0 * rightJost g B (-p) 0)

theorem densityFactor_zero_ne {g x y : ℝ} (hg : 0 < g) (B : ℝ) (hx : 0<x) (hy : 0<y) :
    densityFactor g B x y 0 ≠ 0 := by
  simp [densityFactor, regularValue, dirichletNumerator_zero_ne hg B hx,
    dirichletNumerator_zero_ne hg B hy, wronskian_zero_ne hg B, rightJost_zero_ne hg.le]

private theorem profile_at {g : ℝ} (hg : 0 ≤ g) {p w : ℂ}
    (hp : ‖p‖ < 1/2) (hw : ‖w‖ < 1) : ContinuousAt (fun k : ℂ => profile g k w) p :=
  (profile_continuousOn hg hw).continuousAt (continuous_norm.continuousAt.eventually_le_const hp)

private theorem jost_at {g : ℝ} (hg : 0 ≤ g) (B x : ℝ) {p : ℂ} (hp : ‖p‖ < 1/2) :
    ContinuousAt (fun k : ℂ => rightJost g B k x) p := by
  apply ContinuousAt.mul
  · fun_prop
  · apply profile_at hg hp
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wallArgument_mem B x).1] using
      (wallArgument_mem B x).2

private theorem wronskian_at {g : ℝ} (hg : 0 ≤ g) (B : ℝ) {p : ℂ} (hp : ‖p‖ < 1/2) :
    ContinuousAt (wronskian g B) p := by
  have hJ := jost_at hg B B hp
  have hH := profile_at hg hp (by norm_num : ‖(1/2:ℂ)‖ < 1)
  have hd := (crestDerivative_continuousOn hg).continuousAt
    (continuous_norm.continuousAt.eventually_le_const hp)
  unfold wronskian
  fun_prop (disch := assumption)

private theorem numerator_at {g : ℝ} (hg : 0 ≤ g) (B x : ℝ) {p : ℂ} (hp : ‖p‖ < 1/2) :
    ContinuousAt (fun k => dirichletNumerator g B k x) p :=
  ((jost_at hg B 0 hp).mul (jost_at hg B (2*B-x) hp)).sub
    ((jost_at hg B (2*B) hp).mul (jost_at hg B x hp))

private theorem density_cont_near_zero {g : ℝ} (hg : 0 < g) (B x y : ℝ) :
    ∀ᶠ p in 𝓝 (0:ℂ), ContinuousAt (densityFactor g B x y) p := by
  have hn : ∀ᶠ p in 𝓝 (0:ℂ), ‖p‖ < 1/2 :=
    continuous_norm.continuousAt.eventually_lt_const (by norm_num)
  have hj := (jost_at hg.le B 0 (p:=0) (by norm_num)).eventually_ne (rightJost_zero_ne hg.le B 0)
  have hw := (wronskian_at hg.le B (p:=0) (by norm_num)).eventually_ne (wronskian_zero_ne hg B)
  have hm : ∀ᶠ p in 𝓝 (0:ℂ), rightJost g B (-p) 0 ≠ 0 :=
    (show Tendsto (fun p : ℂ => -p) (𝓝 0) (𝓝 0) by simpa using (continuous_neg.continuousAt (x:= (0:ℂ))).tendsto).eventually hj
  filter_upwards [hn,hj,hw,hm] with p hp hJ hW hM
  have hnum := ((numerator_at hg.le B x hp).div (wronskian_at hg.le B hp) hW).mul
    ((numerator_at hg.le B y hp).div (wronskian_at hg.le B hp) hW)
  have hden := (jost_at hg.le B 0 hp).mul
    ((jost_at hg.le B 0 (p:=-p) (by simpa using hp)).comp (continuous_neg.continuousAt (x := p)))
  convert hnum.div hden (mul_ne_zero hJ hM) using 1; rfl

def downMomentum (s : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) * (Real.sqrt s : ℂ)

def cutMultiplier (g B x y : ℝ) (s : ℝ) : ℂ :=
  Complex.exp (-3*(Real.pi : ℂ)*Complex.I/4) / (Real.pi : ℂ) *
    densityFactor g B x y (downMomentum s)

theorem matched_local_cut_limit {g x y : ℝ} (hg : 0 < g) (B : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    ∃ δ : ℝ, 0 < δ ∧
      let c := (Real.sqrt Real.pi / 2) • cutMultiplier g B x y 0
      c ≠ 0 ∧ Tendsto (fun t : ℝ => (t^(3/2:ℝ)) •
        ABCFormal.finiteThreshold (cutMultiplier g B x y) δ t) atTop (𝓝 c) := by
  have h0 : downMomentum 0 = 0 := by simp [downMomentum]
  have hc : Continuous downMomentum := by unfold downMomentum; fun_prop
  have ht : Tendsto downMomentum (𝓝 0) (𝓝 0) := h0 ▸ hc.continuousAt
  have he : ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt (cutMultiplier g B x y) s := by
    filter_upwards [ht.eventually (density_cont_near_zero hg B x y)] with s hs
    exact continuousAt_const.mul (hs.comp hc.continuousAt)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r/2, by positivity, ?_, ?_⟩
  · apply smul_ne_zero (by positivity : (Real.sqrt Real.pi/2) ≠ 0)
    unfold cutMultiplier
    rw [h0]
    exact mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast Real.pi_ne_zero))
      (densityFactor_zero_ne hg B hx hy)
  · apply ABCFormal.finiteThreshold_limit (by positivity)
    intro s hs
    apply (h ?_).continuousWithinAt
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    linarith [hs.2]

end ABCFormal.PoschlSeries
