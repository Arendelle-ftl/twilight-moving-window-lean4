import ABCFormal.PoschlPoleLimit
import ABCFormal.PoschlPoleCrestDecay
import ABCFormal.PoschlGroundPole
import ABCFormal.SturmPositive

/-! Spatial sign of the first exponential-wall limiting state. The proof
uses local convergence of the regular pole wave, its vanishing value at the
receding crest, and a maximum principle on the intervening forbidden segment. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Real
open scoped Topology

private theorem flank_floor {c q R x : ℝ} (hc : 0<c) (hq : 0<q) (hR : R≤x) (hx : x≤log (c*q)) :
    (exp R/c)^2≤cavityPotential q c x := by
  let B := log (c*q)
  have h1 : exp (x-B)≤exp (B-x) := exp_le_exp.mpr (by linarith)
  have h2 : cosh (x-B)≤c*q/exp x := by
    rw [cosh_eq,neg_sub,← exp_log (mul_pos hc hq),← exp_sub]
    change (exp (x-B)+exp (B-x))/2≤exp (B-x)
    linarith
  have h3 := (le_div_iff₀ (exp_pos x)).mp h2
  have hh : exp R/c≤q/cosh (x-B) := by
    apply (div_le_div_iff₀ hc (cosh_pos _)).mpr
    nlinarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr hR) (cosh_pos (x-B)).le]
  simpa only [cavityPotential,div_pow,B] using pow_le_pow_left₀ (div_nonneg (exp_pos _).le hc.le) hh 2

/-- The limiting Dirichlet solution has decreasing absolute value on the
forbidden flank to the right of R. -/
theorem pole_limit_forbidden_antitone {P : ℝ→ℂ} {u v : ℝ→ℝ} {c p₀ R : ℝ}
    (hc : 0<c) (hp₀ : 0<p₀) (hp₁ : p₀<1/2) (hP : Tendsto P atTop (𝓝 (p₀:ℂ)))
    (hz : ∀ᶠ q in atTop, rightJost (q^2) (log (c*q)) (P q) 0=0)
    (hR : 0≤R) (hfloor : p₀<exp R/c)
    (hiv : ABCFormal.DirichletZeroSolution (fun x => liouvillePotential c x-p₀^2) u v) :
    AntitoneOn (fun x => |u x|) (Ici R) := by
  intro x hx y _ hxy
  have hx0 := hR.trans hx
  have hy0 := hx0.trans hxy
  let f := fun q x => pairRegular (q^2) (log (c*q)) (P q) x
  let B := fun q : ℝ => log (c*q)
  have hlim (s : ℝ) (hs : 0≤s) : Tendsto (fun q => ‖f q s‖) atTop (𝓝 |u s|) := by
    have H := (cavityData_liouville_limit hc hp₀ hp₁ hP hiv hs).tendsto_at (right_mem_Icc.mpr hs)
    have J := (continuous_fst.continuousAt.tendsto.comp H).norm
    simpa only [Function.comp_apply,cavityData,f,Complex.norm_real,Real.norm_eq_abs] using J
  have hB : Tendsto B atTop atTop := Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hpn : ‖(p₀:ℂ)‖<1/2 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀] using hp₁
  have hre : Tendsto (fun q => ((P q)^2).re) atTop (𝓝 (p₀^2)) := by
    simpa only [Function.comp_def,← Complex.ofReal_pow,Complex.ofReal_re] using
      ((Complex.continuous_re.tendsto _).comp (hP.pow 2))
  have hbound := hre.eventually (gt_mem_nhds (pow_lt_pow_left₀ hfloor hp₀.le (by decide : (2:ℕ)≠0)))
  have hj : ∀ᶠ q in atTop, ‖f q y‖≤max ‖f q x‖ ‖f q (B q)‖ := by
    filter_upwards [hP.norm.eventually_le_const hpn,hP.eventually_ne (Complex.ofReal_ne_zero.mpr hp₀.ne'),hB.eventually_ge_atTop y,
      hbound,eventually_gt_atTop (0:ℝ)] with q hp hn hqy he hq
    obtain ⟨df,_,_,hdata⟩ := pairRegular_spatial_IVP (sq_nonneg q) hp hn (B q)
    exact ABCFormal.Forbidden.forbidden_norm_max (V:=cavityPotential q c) (z:=(P q)^2)
      (fun a => (hdata a).1) (fun a => (hdata a).2)
      (fun a ha => he.le.trans (flank_floor hc hq (hx.trans ha.1) ha.2)) ⟨hxy,hqy⟩
  have H := le_of_tendsto_of_tendsto (hlim y hy0) ((hlim x hx0).max (pole_regular_crest_decay hc hp₀ hp₁ hP hz)) hj
  simpa only [max_eq_left (abs_nonneg (u x))] using H

/-- A first branch that reaches the forbidden flank before phase π is
strictly positive on the entire open half-line. -/
theorem limiting_regular_positive {P : ℝ→ℂ} {u v : ℝ→ℝ} {c p₀ R : ℝ}
    (hc : 0<c) (hp₀ : 0<p₀) (hp₁ : p₀<1/2) (hP : Tendsto P atTop (𝓝 (p₀:ℂ)))
    (hz : ∀ᶠ q in atTop, rightJost (q^2) (log (c*q)) (P q) 0=0)
    (hR : 0<R) (hphase : p₀*R<π) (hfloor : p₀<exp R/c)
    (hiv : ABCFormal.DirichletZeroSolution (fun x => liouvillePotential c x-p₀^2) u v) :
    ∀ x, 0<x → 0<u x := by
  classical
  have hleft {x : ℝ} (hx : 0<x) (h : x≤R) : 0<u x :=
    ABCFormal.dirichlet_positive_before_pi hp₀ hx ((mul_le_mul_of_nonneg_left h hp₀.le).trans_lt hphase)
      (fun t _ => by dsimp [liouvillePotential];positivity) hiv
  have hm := pole_limit_forbidden_antitone hc hp₀ hp₁ hP hz hR.le hfloor hiv
  have hne {x : ℝ} (hx : R≤x) : u x≠0 := by
    intro heq
    have hconst : HasDerivWithinAt u 0 (Ici x) x :=
      (hasDerivWithinAt_const x (Ici x) (0:ℝ)).congr_of_mem (fun t ht => by
        have hl := hm hx (hx.trans ht) ht
        simp only [heq,abs_zero,abs_nonpos_iff] at hl
        exact hl) self_mem_Ici
    have hv := (hiv.u_right x (hR.le.trans hx)).derivWithin (uniqueDiffOn_Ici x x self_mem_Ici)
    rw [hconst.derivWithin (uniqueDiffOn_Ici x x self_mem_Ici)] at hv
    apply ((ABCFormal.regular_data_ne_zero (by unfold liouvillePotential;fun_prop) hiv
      (hR.le.trans hx)).resolve_left (not_not.mpr heq)) hv.symm
  intro x hx
  rcases le_total x R with h|h
  · exact hleft hx h
  · apply lt_of_not_ge
    intro hneg
    obtain ⟨y,hy,hzero⟩ := intermediate_value_Icc' h
      (hiv.u_cont.mono (fun _ ht => hR.le.trans ht.1)) ⟨hneg,(hleft hR le_rfl).le⟩
    exact hne hy.1 hzero

/-- Every first-mode family selected by its physical wall determinant has
an eventually nodeless limiting regular mode at fixed c. -/
theorem first_mode_nodeless {P₀ : ℝ→ℝ}
    (hW : Tendsto (fun c => P₀ c*log c) atTop (𝓝 π))
    (hroot : ∀ᶠ c : ℝ in atTop, 0<P₀ c ∧ P₀ c<1/2 ∧ limitingWall c (P₀ c)=0 ∧
      deriv (limitingWall c) (P₀ c:ℂ)≠0) :
    ∀ᶠ c : ℝ in atTop, ∀ u v, ABCFormal.DirichletZeroSolution
      (fun x => liouvillePotential c x-(P₀ c)^2) u v → ∀ x, 0<x → 0<u x := by
  obtain ⟨A,_,hA⟩ := first_mode_phase_error hW (hroot.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have hsmall : Tendsto P₀ atTop (𝓝 0) := by
    apply (hW.div_atTop Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with c hc
    exact mul_div_cancel_right₀ _ (Real.log_pos hc).ne'
  filter_upwards [hA,hroot,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop (A+1),
    hsmall.eventually (gt_mem_nhds (exp_pos (-(A+1))))] with c ha hr hc hlog hp u v hiv
  obtain ⟨r,_,P,hP,hpole,_⟩ := poles_of_simple_limit (zero_lt_one.trans hc) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  apply limiting_regular_positive (R:=log c-(A+1)) (zero_lt_one.trans hc) hr.1 hr.2.1 hP
    (hpole.mono fun _ hh => hh.2.2.2.1) (by linarith) (by nlinarith [hr.1]) _ hiv
  rw [Real.exp_sub,Real.exp_log (zero_lt_one.trans hc)]
  rw [Real.exp_neg] at hp
  convert hp using 1
  field_simp [(zero_lt_one.trans hc).ne']

end ABCFormal.PoschlSeries
