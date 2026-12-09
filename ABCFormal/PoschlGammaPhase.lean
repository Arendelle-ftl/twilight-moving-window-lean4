import ABCFormal.PoschlCrestPhase

/-! A first-degree polynomial envelope for the finite momentum product and a
joint Euler limit when both its index and its complex momentum vary. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Complex Filter Set MeasureTheory
open scoped Topology BigOperators

theorem phase_product_norm_le {p : ℂ} (hp : ‖p‖ ≤ 1/2) (n : ℕ) :
    ‖phaseProduct p n‖ ≤ (n:ℝ)+1 := by
  induction n with
  | zero => simp [phaseProduct]
  | succ n ih =>
    have hstep : phaseProduct p (n+1) = phaseProduct p n * (((n:ℂ)+1)/((n:ℂ)+1-I*p)) := by
      simp only [phaseProduct,Finset.prod_range_succ]
    have hdn := norm_sub_norm_le ((n:ℂ)+1) (I*p)
    have hnc : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by norm_cast
    rw [hnc,norm_mul,Complex.norm_I,one_mul] at hdn
    have hd : (n:ℝ)+1/2 ≤ ‖(n:ℂ)+1-I*p‖ := by linarith
    rw [hstep,norm_mul,norm_div,hnc,Nat.cast_succ]
    have H := mul_le_mul ih
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ (n:ℝ)+1) (by positivity) hd)
      (div_nonneg (by positivity) (norm_nonneg _)) (by positivity)
    apply H.trans
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

/-- Joint Euler limit on the closed vertical band 1/2≤Re(s)≤3/2. -/
theorem gammaSeq_path {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {S : ι → ℂ} {s : ℂ} {N : ι → ℕ} (hs : 0 < s.re) (hS : Tendsto S l (𝓝 s))
    (hRe : ∀ᶠ i in l, 1/2 ≤ (S i).re ∧ (S i).re ≤ 3/2) (hN : Tendsto N l atTop) :
    Tendsto (fun i => Complex.GammaSeq (S i) (N i)) l (𝓝 (Complex.Gamma s)) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let F := fun i : ι => (Ioc (0:ℝ) (N i:ℝ)).indicator
    (fun x : ℝ => ((1-x/(N i))^(N i):ℝ)*(x:ℂ)^(S i-1))
  let b := fun x : ℝ => Real.exp (-x)*(x^(1/2-1:ℝ)+x^(3/2-1:ℝ))
  have hb : Integrable b μ := by
    simpa only [b,μ,IntegrableOn,mul_add,Pi.add_def] using
      (Real.GammaIntegral_convergent (by norm_num : 0 < (1/2:ℝ))).add
        (Real.GammaIntegral_convergent (by norm_num : 0 < (3/2:ℝ)))
  have hmeas : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ := by
    filter_upwards [hRe] with i hi
    have hh : Integrable (F i) μ := by
      rw [integrable_indicator_iff (measurableSet_Ioc : MeasurableSet (Ioc (_ : ℝ) _)), IntegrableOn,
        Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, ← IntegrableOn, ←
        intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ N i)]
      apply IntervalIntegrable.continuousOn_mul
      · apply intervalIntegral.intervalIntegrable_cpow'
        simp only [sub_re,one_re]
        linarith [hi.1]
      · apply Continuous.continuousOn
        continuity
    exact hh.aestronglyMeasurable
  have hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ b x := by
    filter_upwards [hRe] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have h0 := Real.rpow_nonneg hx.le (1/2-1:ℝ)
    have h1 := Real.rpow_nonneg hx.le (3/2-1:ℝ)
    dsimp only [F,b]
    by_cases hh : x ≤ (N i:ℝ)
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨hx,hh⟩),norm_mul,Complex.norm_of_nonneg
        (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hh (by positivity))) _),
        Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re,one_re]
      apply mul_le_mul (Real.one_sub_div_pow_le_exp_neg hh) _ (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
      rcases le_total x 1 with hx1|hx1
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [hi.1])) h1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hi.2])).trans (le_add_of_nonneg_left h0)
    · rw [indicator_of_notMem (notMem_Ioc_of_gt (lt_of_not_ge hh)),norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg h0 h1)
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l
      (𝓝 ((Real.exp (-x):ℝ)*(x:ℂ)^(s-1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hp := (continuousAt_const_cpow (a:=(x:ℂ)) (b:=s-1)
      (Complex.ofReal_ne_zero.mpr hx.ne')).tendsto.comp (hS.sub_const 1)
    have hpow : Tendsto (fun n : ℕ => (1-x/n)^n) atTop (𝓝 (Real.exp (-x))) := by
      simpa only [neg_div,sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-x)
    have hh := ((Complex.continuous_ofReal.tendsto _).comp (hpow.comp hN)).mul hp
    apply hh.congr'
    filter_upwards [hN.eventually_ge_atTop ⌈x⌉₊] with i hin
    dsimp only [F]
    rw [indicator_of_mem (mem_Ioc.mpr ⟨hx,Nat.ceil_le.mp hin⟩)]
    rfl
  have H := tendsto_integral_filter_of_dominated_convergence b hmeas hbound hb hpt
  rw [Complex.Gamma_eq_integral hs]
  apply H.congr'
  filter_upwards [hN.eventually (eventually_ne_atTop 0),hRe] with i hne hre
  rw [Complex.GammaSeq_eq_approx_Gamma_integral (by linarith [hre.1]) hne,
    intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
  change (∫ x : ℝ, (Ioc (0:ℝ) (N i:ℝ)).indicator _ x ∂volume.restrict (Ioi 0)) = _
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

theorem phase_gamma_path {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P : ι → ℂ} {N : ι → ℕ} {p : ℂ} (hp : ‖p‖ < 1/2) (hP : Tendsto P l (𝓝 p))
    (hN : Tendsto N l atTop) :
    Tendsto (fun i => (N i:ℂ)^(-(I*P i))*phaseProduct (P i) (N i)) l
      (𝓝 (Complex.Gamma (1-I*p))) := by
  let S := fun i => 1-I*P i
  have hS : Tendsto S l (𝓝 (1-I*p)) := tendsto_const_nhds.sub (hP.const_mul I)
  have hb {v : ℂ} (hv : ‖v‖ ≤ 1/2) : 1/2 ≤ (1-I*v).re ∧ (1-I*v).re ≤ 3/2 := by
    have h := abs_le.mp ((Complex.abs_im_le_norm v).trans hv)
    simp [Complex.mul_re]
    constructor <;> linarith [h.1,h.2]
  have hab := hP.norm.eventually_le_const hp
  have hg := gammaSeq_path (s:=1-I*p) (by linarith [(hb hp.le).1]) hS (hab.mono (fun _ hv => hb hv)) hN
  have hn : Tendsto (fun i => (N i:ℂ)⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN))
  have hh := hg.mul ((hS.mul hn).add_const 1)
  simp only [mul_zero,zero_add,mul_one] at hh
  apply hh.congr'
  filter_upwards [hab,hN.eventually (eventually_ne_atTop 0)] with i hq hn'
  rw [phase_euler hq hn']
  dsimp only [S]
  field_simp [Nat.cast_ne_zero.mpr hn']

end ABCFormal.PoschlSeries
