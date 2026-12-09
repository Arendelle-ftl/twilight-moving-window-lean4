import ABCFormal.PoschlState
import ABCFormal.PoschlTeller

/-! Exact comparison bounds for the regular zero-energy solution sampled at
the crest of a high barrier. Its exponentially large crest value distinguishes
this observation from a fixed point inside the well. -/

noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Real
open scoped Topology

private theorem compare_zero {B : ℝ} (hB : 0 ≤ B) {f df : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 B)) (hd : ∀ x ∈ Ico 0 B, HasDerivWithinAt f (df x) (Ici x) x)
    (hpos : ∀ x ∈ Ico 0 B, 0 ≤ df x) : f 0 ≤ f B :=
  image_le_of_deriv_right_le_deriv_boundary (f := fun _ => f 0) (f' := fun _ => 0)
    (a := 0) (b := B) continuousOn_const (fun _ _ => hasDerivWithinAt_const ..) le_rfl hc hd hpos
    (right_mem_Icc.mpr hB)

private def k (q B x : ℝ) := q / cosh (x-B)
private def dk (q B x : ℝ) := -q * sinh (x-B) / (cosh (x-B))^2
private def P (q B x : ℝ) := q * arctan (sinh (x-B))
private theorem dk_spec (q B x : ℝ) : HasDerivAt (k q B) (dk q B x) x := by
  have h := (hasDerivAt_const x q).div
    ((Real.hasDerivAt_cosh _).comp x ((hasDerivAt_id x).sub_const B)) (cosh_pos _).ne'
  exact h.congr_deriv (by simp [dk])
private theorem dP_spec (q B x : ℝ) : HasDerivAt (P q B) (k q B x) x := by
  have h := (((hasDerivAt_arctan _).comp x ((hasDerivAt_sinh _).comp x
    ((hasDerivAt_id x).sub_const B)))).const_mul q
  refine h.congr_deriv ?_
  have hh := Real.cosh_sq_sub_sinh_sq (x-B)
  dsimp [k]
  rw [show 1 + sinh (x-B)^2 = cosh (x-B)^2 by linarith]
  field_simp [(cosh_pos (x-B)).ne']

/-- A Dirichlet zero-energy solution in a nonnegative potential bounded by
q² satisfies a uniform derivative estimate on the whole half-line. -/
theorem slope_le_one_add {q : ℝ} (hq : 0 ≤ q) {V u v : ℝ → ℝ}
    (h : ABCFormal.DirichletZeroSolution V u v) (hV : ∀ x, 0 ≤ x → 0 ≤ V x)
    (hcap : ∀ x, 0 ≤ x → V x ≤ q^2) {t : ℝ} (ht : 0 ≤ t) : v t ≤ 1+q*u t := by
  have hu (x : ℝ) (hx : 0 ≤ x) : 0 ≤ u x := hx.trans (h.lower_bounds hV x hx).1
  have hv (x : ℝ) (hx : 0 ≤ x) : 0 ≤ v x := zero_le_one.trans (h.lower_bounds hV x hx).2
  have sub : Icc 0 t ⊆ Ici 0 := fun x hx => hx.1
  have cd := compare_zero ht ((continuousOn_const.mul ((h.u_cont.mono sub).pow 2)).sub ((h.v_cont.mono sub).pow 2))
    (df:=fun x => 2*u x*v x*(q^2 - V x))
    (fun x hx => ((((h.u_right x hx.1).pow 2).const_mul (q^2)).sub ((h.v_right x hx.1).pow 2)).congr_deriv (by ring))
    (fun x hx => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hu x hx.1)) (hv x hx.1))
      (sub_nonneg.mpr (hcap x hx.1)))
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, h.u_zero,h.v_zero,zero_pow (by decide : 2≠0),one_pow,mul_zero,zero_sub] at cd
  by_contra! hh
  have hqu := mul_nonneg hq (hu t ht)
  nlinarith [mul_self_lt_mul_self (show 0 ≤ 1+q*u t by linarith) hh]

/-- Exponential crest bounds with explicit polynomial correction. -/
theorem crest_log_bounds {q B : ℝ} (hq : 1 ≤ q) (hB : 1 ≤ B) :
    let u := (regularValue (q^2) B 0 B).re
    q * arctan (sinh B) - log (3*q) ≤ log u ∧
    log u ≤ q * arctan (sinh B) + B := by
  let u := fun x => (regularValue (q^2) B 0 x).re
  obtain ⟨v, hsol⟩ := regularValue_zero_real_IVP (sq_pos_of_pos (by linarith : 0 < q)) B
  have hV (x : ℝ) (_ : 0 ≤ x) : 0 ≤ q^2 / cosh (x-B)^2 := by positivity
  have hu (x : ℝ) (hx : 0 ≤ x) : 0 ≤ u x := hx.trans (hsol.lower_bounds hV x hx).1
  have hv (x : ℝ) (hx : 0 ≤ x) : 0 ≤ v x := zero_le_one.trans (hsol.lower_bounds hV x hx).2
  have hp (x : ℝ) : 0 < k q B x := div_pos (by linarith) (cosh_pos _)
  have hs (x : ℝ) (hx : x ≤ B) : 0 ≤ dk q B x := by
    unfold dk
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (sinh_nonpos_iff.mpr (sub_nonpos.mpr hx))) (sq_nonneg _)
  let w := fun x => exp (-P q B x)
  have dw (x : ℝ) : HasDerivAt w (-k q B x * w x) x := by
    simpa [w,mul_comm] using (dP_spec q B x).neg.exp
  have hc (f df : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (df x) x) := (continuous_iff_continuousAt.mpr
    (fun x => (hd x).continuousAt)).continuousOn (s:=Icc 0 B)
  have hk := hc _ _ (dk_spec q B)
  have hw := hc _ _ dw
  have hb : 0 ≤ B := by linarith
  have sub : Icc 0 B ⊆ Ici 0 := fun x hx => hx.1
  have cu : ContinuousOn u (Icc 0 B) := hsol.u_cont.mono sub
  have cv := hsol.v_cont.mono sub
  have du (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt u (v x) (Ici x) x := hsol.u_right x hx
  have dv (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt v ((k q B x)^2*u x) (Ici x) x := by
    simpa only [k,div_pow] using hsol.v_right x hx
  have lo := compare_zero hb ((hk.mul cu |>.add cv).mul hw) (df:=fun x => dk q B x * u x * w x)
    (fun x hx => (((((dk_spec q B x).hasDerivWithinAt.mul (du x hx.1)).add (dv x hx.1)).mul
      (dw x).hasDerivWithinAt).congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply]; ring)))
    (fun x hx => mul_nonneg (mul_nonneg (hs x hx.2.le) (hu x hx.1)) (exp_pos _).le)
  have hi := compare_zero hb (((cu.add (cv.div hk (fun x _ => (hp x).ne'))).mul hw).neg)
    (df:=fun x => v x * dk q B x / (k q B x)^2 * w x)
    (fun x hx => (((((du x hx.1).add ((dv x hx.1).div (dk_spec q B x).hasDerivWithinAt (hp x).ne')).mul
      (dw x).hasDerivWithinAt).neg).congr_deriv (by
        simp only [Pi.add_apply, Pi.div_apply]
        field_simp [(hp x).ne']; ring)))
    (fun x hx => mul_nonneg (div_nonneg (mul_nonneg (hv x hx.1) (hs x hx.2.le)) (sq_nonneg _)) (exp_pos _).le)
  have h0 : u 0 = 0 := hsol.u_zero
  have h1 : v 0 = 1 := hsol.v_zero
  let I := q*arctan (sinh B)
  have hk0 : k q B 0 = q/cosh B := by simp [k]
  have hkB : k q B B = q := by simp [k]
  have hw0 : w 0 = exp I := by simp [w,P,I]
  have hwB : w B = 1 := by simp [w,P]
  simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply,h0,h1,hk0,hkB,hw0,hwB,mul_zero,zero_add,one_mul,mul_one,neg_le_neg_iff] at lo hi
  have huB : 1 ≤ u B := hB.trans (hsol.lower_bounds hV B hb).1
  have hqu : 1 ≤ q*u B := one_le_mul_of_one_le_of_one_le hq huB
  have hvB : v B ≤ 1+q*u B := slope_le_one_add (by linarith) hsol hV (fun x _ =>
    div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_cosh (x-B)))) hb
  have hlow : exp I ≤ (3*q)*u B := by nlinarith
  have hupp : u B ≤ exp I * exp B := by
    have hcosh : cosh B ≤ exp B := by rw [cosh_eq]; linarith [exp_le_exp.mpr (by linarith : -B ≤ B)]
    have htop : 1/(q/cosh B) ≤ exp B := by
      rw [one_div_div]
      exact ((div_le_iff₀ (by linarith : 0 < q)).mpr (by nlinarith [mul_nonneg (exp_pos B).le (sub_nonneg.mpr hq)]))
    nlinarith [mul_le_mul_of_nonneg_right htop (exp_pos I).le, div_nonneg (hv B hb) (by linarith : 0 ≤ q)]
  have hl := Real.log_le_log (exp_pos I) hlow
  have hh := Real.log_le_log (zero_lt_one.trans_le huB) hupp
  rw [Real.log_exp,Real.log_mul (by positivity) (zero_lt_one.trans_le huB).ne'] at hl
  rw [Real.log_mul (exp_pos _).ne' (exp_pos _).ne',Real.log_exp,Real.log_exp] at hh
  exact ⟨by change I-log (3*q) ≤ log (u B); linarith, hh⟩

/-- Exponential growth at the crest for every receding wall with B=o(q). -/
theorem crest_log_cost {B : ℝ → ℝ} (hB : Tendsto B atTop atTop)
    (hsub : Tendsto (fun q => B q/q) atTop (𝓝 0)) :
    Tendsto (fun q : ℝ => log ((regularValue (q^2) (B q) 0 (B q)).re)/q) atTop (𝓝 (π/2)) := by
  have ha := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
    (sinhOrderIso.tendsto_atTop.comp hB)
  have hlog : Tendsto (fun q : ℝ => log q/q) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlog3 : Tendsto (fun q : ℝ => log (3*q)/q) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=log 3)).div_atTop (tendsto_id (α:=ℝ))
    have hh := h.add hlog
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    simp only [id_eq, Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hq.ne',add_div]
  have hl := ha.sub hlog3
  have hu := ha.add hsub
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (1:ℝ),hB.eventually_ge_atTop 1] with q hq hb
    change arctan (sinh (B q)) - log (3*q)/q ≤ _
    have h := (crest_log_bounds hq hb).1
    rw [le_div_iff₀ (by linarith : 0<q)]
    nlinarith [div_mul_cancel₀ (log (3*q)) (by linarith : q≠0)]
  · filter_upwards [eventually_ge_atTop (1:ℝ),hB.eventually_ge_atTop 1] with q hq hb
    change _ ≤ arctan (sinh (B q)) + B q/q
    have h := (crest_log_bounds hq hb).2
    rw [div_le_iff₀ (by linarith : 0<q)]
    nlinarith [div_mul_cancel₀ (B q) (by linarith : q≠0)]

end ABCFormal.PoschlSeries
