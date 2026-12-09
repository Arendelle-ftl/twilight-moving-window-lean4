import ABCFormal.PoschlSlopeResult

/-! A strictly smaller exponential scale for the outgoing Jost wave at the
crest than for its spatial derivative at the Dirichlet pole wall. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Real Complex
open scoped Topology

private theorem rescale_coeff (q : ℝ) (p : ℂ) (n : ℕ) :
    ‖coeff (q^2) p n‖ ≤ (16/9:ℝ)^n*‖coeff ((3*q/4)^2) p n‖ := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have ha : 0≤numerator (q^2) n := by unfold numerator; positivity
    have hb : 0≤numerator ((3*q/4)^2) n := by unfold numerator; positivity
    have h : numerator (q^2) n ≤ (16/9)*numerator ((3*q/4)^2) n := by
      dsimp [numerator];nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
    simp only [coeff,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [pow_succ]
    exact (mul_le_mul ih h ha (by positivity)).trans_eq (by ring)

private theorem crest_profile_bound {q : ℝ} (hq : 2≤q) {p : ℂ} (hp : ‖p‖≤1/2) :
    ‖profile (q^2) p (1/2)‖ ≤ 9*(1+2*(3*q/4)^2)*Real.exp (Real.pi*(3*q/4)) := by
  let D := (1+2*(3*q/4)^2)*Real.exp (Real.pi*(3*q/4))
  have hg := (hasSum_geometric_of_lt_one (by norm_num : 0≤(8/9:ℝ)) (by norm_num : (8/9:ℝ)<1)).mul_left D
  have hh : ‖profile (q^2) p (1/2)‖ ≤ D*(1-8/9)⁻¹ := by
    apply tsum_of_norm_bounded hg
    intro n
    rw [norm_mul,norm_pow,show ‖(1/2:ℂ)‖=(1/2:ℝ) by norm_num]
    have h := (rescale_coeff q p n).trans
      (mul_le_mul_of_nonneg_left (coeff_cap (q:=3*q/4) (by linarith) hp n) (by positivity))
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0≤(1/2:ℝ)^n)).trans_eq
    change (16/9:ℝ)^n*D*(1/2:ℝ)^n = _
    rw [mul_right_comm,← mul_pow]
    norm_num;ring
  convert hh using 1
  dsimp [D];ring

/-- The regular solution at a true near-real pole tends to zero at the
moving crest, even after removing the wall normalization. -/
theorem pole_regular_crest_decay {P : ℝ→ℂ} {c p₀ : ℝ} (hc : 0<c) (hp₀ : 0<p₀)
    (hp₁ : p₀<1/2) (hP : Tendsto P atTop (𝓝 (p₀:ℂ)))
    (hz : ∀ᶠ q in atTop, rightJost (q^2) (Real.log (c*q)) (P q) 0=0) :
    Tendsto (fun q : ℝ => ‖pairRegular (q^2) (Real.log (c*q)) (P q) (Real.log (c*q))‖) atTop (𝓝 0) := by
  obtain ⟨hD,_,hDn⟩ := cavity_pole_slope_actions hc hp₀ hp₁ hP hz
  have hs := tendsto_id.const_mul_atTop Real.pi_pos
  have hl : Tendsto (fun q : ℝ => Real.log q/q) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hk : Tendsto (fun q : ℝ => Real.log (27*c*q^3)/(Real.pi*q)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=Real.log (27*c))).div_atTop hs |>.add (hl.const_mul (3/Real.pi))
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hq.ne'),Real.log_pow]
    simp only [id_eq]
    field_simp [Real.pi_ne_zero, hq.ne']; norm_num; ring
  have hpn : ‖(p₀:ℂ)‖<1/2 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀] using hp₁
  have hsmall : Tendsto (fun q : ℝ => Real.exp (-(Real.pi*q/16))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_neg_atTop_nhds_zero.comp
    exact hs.atTop_div_const (by norm_num)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hsmall
  filter_upwards [eventually_ge_atTop (2:ℝ),(tendsto_id.const_mul_atTop hc).eventually_ge_atTop 1,
    hD.eventually (lt_mem_nhds (by norm_num : (7/8:ℝ)<1)),hk.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    hP.norm.eventually_le_const hpn, hP.eventually_ne (Complex.ofReal_ne_zero.mpr hp₀.ne'),hz,hDn] with q hq hcq hd hK hp hn hzero hdn
  let B := Real.log (c*q)
  have hq0 : 0<q := by linarith
  have hπ : 0<Real.pi*q := mul_pos Real.pi_pos hq0
  have hJ := congrArg norm (pairRegular_at_pole (sq_nonneg q) hp hn B hzero B)
  rw [norm_mul] at hJ
  have hph : ‖Complex.exp (I*P q*B)‖≤c*q := by
    rw [Complex.norm_exp,← Real.exp_log (mul_pos hc hq0)]
    apply Real.exp_le_exp.mpr
    have hneg := (neg_le_abs _).trans ((Complex.abs_im_le_norm (P q)).trans hp)
    have hb : 0≤B := Real.log_nonneg hcq
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      one_mul,mul_zero,sub_zero,zero_sub]
    exact mul_le_of_le_one_left hb (by linarith)
  have hw : (wallArgument B B:ℂ)=(1/2:ℂ) := by simp [wallArgument];norm_num
  have hf : ‖rightJost (q^2) B (P q) B‖ ≤ (27*c*q^3)*Real.exp (Real.pi*(3*q/4)) := by
    rw [rightJost,norm_mul,hw]
    apply (mul_le_mul hph (crest_profile_bound hq hp) (norm_nonneg _) (mul_pos hc hq0).le).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    nlinarith [mul_nonneg (mul_pos hc hq0).le (show 0≤q^2-1 by nlinarith [sq_nonneg (q-1)])]
  rw [lt_div_iff₀ hπ] at hd
  rw [div_lt_iff₀ hπ] at hK
  have hlow := Real.exp_le_exp.mpr hd.le
  rw [Real.exp_log hdn.1] at hlow
  have hhi := Real.exp_le_exp.mpr hK.le
  rw [Real.exp_log (by positivity)] at hhi
  have htotal : ‖rightJost (q^2) B (P q) B‖ ≤ Real.exp (-(Real.pi*q/16))*‖wallSlope q c (P q)‖ := by
    apply hf.trans
    calc
      _ ≤ Real.exp (1/16*(Real.pi*q))*Real.exp (Real.pi*(3*q/4)) := by gcongr
      _ = Real.exp (-(Real.pi*q/16))*Real.exp (7/8*(Real.pi*q)) := by rw [← Real.exp_add,← Real.exp_add];congr 1;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  rw [hJ] at htotal
  change ‖wallSlope q c (P q)‖*‖pairRegular (q^2) B (P q) B‖ ≤ _ at htotal
  exact (le_of_mul_le_mul_left (htotal.trans_eq (mul_comm ..)) hdn.1)

end ABCFormal.PoschlSeries
