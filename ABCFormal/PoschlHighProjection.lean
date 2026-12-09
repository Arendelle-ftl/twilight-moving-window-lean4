import ABCFormal.PoschlHigh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! High-momentum bound for the actual spatial projection of the outgoing
Pöschl–Teller wave. One integration by parts controls the plane wave and the
Gauss series supplies one inverse power for the remainder. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter MeasureTheory Complex
open scoped Topology Interval
private def plane (p : ℂ) (x : ℝ) := Complex.exp (I*p*x)
private theorem plane_cont (p : ℂ) : Continuous (plane p) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
private theorem plane_deriv (p : ℂ) (x : ℝ) : HasDerivAt (plane p) ((I*p)*plane p x) x := by
  have h := ((hasDerivAt_id (x:ℂ)).const_mul (I*p)).cexp
  change HasDerivAt (fun y : ℝ => Complex.exp (I*p*y)) _ x
  simpa [plane, mul_comm _ (Complex.exp _)] using h.comp_ofReal
private theorem plane_bound {p : ℂ} (hp : -(1/2:ℝ)≤p.im) {L x : ℝ} (hx : x∈Icc 0 L) :
    ‖plane p x‖ ≤ Real.exp L := by
  rw [plane,Complex.norm_exp,Complex.mul_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply Real.exp_le_exp.mpr
  nlinarith [hx.2,mul_nonneg (show 0≤1+p.im by linarith) hx.1]

/-- Joint continuity on a full horizontal momentum strip and compact spatial
interval. -/
theorem jost_joint_strip {g : ℝ} (hg : 0≤g) (B : ℝ) :
    Continuous (fun t : {p : ℂ // -(1/2:ℝ)<p.im} × ℝ => rightJost g B t.1 t.2) := by
  let D := {p : ℂ // -(1/2:ℝ)<p.im}
  have hp : Continuous (fun t : D×ℝ => (t.1:ℂ)) := continuous_subtype_val.comp continuous_fst
  have hw : Continuous (wallArgument B) := by
    change Continuous (fun x : ℝ => 1 / (1 + Real.exp (2*(x-B))))
    fun_prop (disch := intro x; positivity)
  let w := fun t : D×ℝ => (wallArgument B t.2 : ℂ)
  have cw : Continuous w := Complex.continuous_ofReal.comp (hw.comp continuous_snd)
  apply Continuous.mul (Complex.continuous_exp.comp ((continuous_const.mul hp).mul
    (Complex.continuous_ofReal.comp continuous_snd)))
  apply continuous_iff_continuousAt.mpr
  intro t
  let r := (1+wallArgument B t.2)/2
  have hn (y : D×ℝ) : ‖w y‖=wallArgument B y.2 := by
    simp [w,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wallArgument_mem B y.2).1]
  have ht : ‖w t‖<r := by rw [hn]; dsimp [r]; linarith [(wallArgument_mem B t.2).2]
  have hr : r<1 := by dsimp [r]; linarith [(wallArgument_mem B t.2).2]
  let S := {y : D×ℝ | ‖w y‖≤r}
  have hS : S∈𝓝 t := cw.norm.continuousAt.eventually_le_const ht
  obtain ⟨M,hM⟩ := major_bounded hg
  have hM0 : 0≤M := (by norm_num [major] : 0≤major g 0).trans (hM 0)
  have cc (n : ℕ) : Continuous (fun y : D×ℝ => coeff g y.1 n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      apply (ih.mul continuous_const).div (continuous_const.mul
        (continuous_const.sub (continuous_const.mul hp)))
      intro y
      simp only [Pi.mul_apply, Pi.sub_apply]
      apply mul_ne_zero (by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0))
      intro he
      have h := congrArg Complex.re he
      simp [Complex.mul_re] at h
      linarith [y.1.2, Nat.cast_nonneg (α:=ℝ) n]
  have ctr : ContinuousOn (fun y : D×ℝ => profile g y.1 (w y)) S := by
    apply continuousOn_tsum (u:=fun n : ℕ => M*r^n)
    · exact fun n => ((cc n).mul (cw.pow n)).continuousOn
    · exact (summable_geometric_of_lt_one ((norm_nonneg _).trans ht.le) hr).mul_left M
    · intro n y hy
      rw [norm_mul,norm_pow]
      exact mul_le_mul ((coeff_bound_strip hg y.1.2.le n).trans (hM n))
        (pow_le_pow_left₀ (norm_nonneg _) hy n) (by positivity) hM0
  exact ctr.continuousAt hS

set_option maxHeartbeats 500000 in
private theorem plane_projection_bound {L : ℝ} (hL : 0≤L) {ψ dψ : ℝ→ℝ}
    (hcu : Continuous ψ) (hψ : ∀ x∈Icc 0 L, HasDerivAt ψ (dψ x) x) (hdψ : Continuous dψ) (p : ℂ)
    (hp : -(1/2:ℝ)≤p.im) {D : ℝ} (hD : ∀ x∈Icc 0 L, ‖dψ x‖≤D) :
    |p.re| *‖∫ x in (0:ℝ)..L, plane p x*(ψ x:ℂ)‖ ≤
      Real.exp L*(‖ψ L‖+‖ψ 0‖)+Real.exp L*D*L := by
  let e := plane p
  have ce := plane_cont p
  have cu := Complex.continuous_ofReal.comp hcu
  have cd := Complex.continuous_ofReal.comp hdψ
  have de (x : ℝ) (hx : x∈Icc 0 L) : HasDerivAt (fun y => e y*(ψ y:ℂ))
      ((I*p)*(e x*ψ x)+e x*(dψ x)) x :=
    ((plane_deriv p x).mul (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hψ x hx))).congr_deriv (by dsimp [e]; ring)
  have dI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=L) (fun x hx => de x (uIcc_of_le hL ▸ hx))
    (((continuous_const.mul (ce.mul cu)).add (ce.mul cd)).intervalIntegrable _ _)
  have int1 : IntervalIntegrable (fun x => (I*p)*(e x*(ψ x:ℂ))) volume 0 L :=
    ((continuous_const.mul (ce.mul cu)).intervalIntegrable 0 L)
  have int2 : IntervalIntegrable (fun x => e x*(dψ x:ℂ)) volume 0 L := (ce.mul cd).intervalIntegrable 0 L
  rw [intervalIntegral.integral_add int1 int2,intervalIntegral.integral_const_mul] at dI
  let K := ∫ x in (0:ℝ)..L,e x*(ψ x:ℂ)
  let J := ∫ x in (0:ℝ)..L,e x*(dψ x:ℂ)
  have H : I*p*K = (e L*(ψ L:ℂ)-e 0*(ψ 0:ℂ))-J := by linear_combination dI
  have Jbound : ‖J‖≤Real.exp L*D*L := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=Real.exp L*D) ?_).trans_eq
    · simp [abs_of_nonneg hL]
    intro x hx
    have hx' : x∈Icc 0 L := ⟨(uIoc_of_le hL ▸ hx).1.le,(uIoc_of_le hL ▸ hx).2⟩
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul (plane_bound hp hx') (hD x hx') (norm_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ‖p‖*‖K‖ := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm p) (norm_nonneg _)
    _ = ‖I*p*K‖ := by simp
    _ ≤ ‖e L*(ψ L:ℂ)‖+‖e 0*(ψ 0:ℂ)‖+‖J‖ := by
      rw [H]; exact (norm_sub_le ..).trans (add_le_add_left (norm_sub_le ..) _)
    _ ≤ _ := by
      simp only [norm_mul,Complex.norm_real,mul_add]
      gcongr
      · exact plane_bound hp (right_mem_Icc.mpr hL)
      · exact plane_bound hp (left_mem_Icc.mpr hL)

set_option maxHeartbeats 700000 in
/-- Uniform weighted high-momentum projection. Both endpoints may have
nonzero boundary data. The bound is uniform in the displayed strip. -/
theorem high_jost_projection_interval {g L : ℝ} (hg : 0≤g) (B : ℝ) (hL : 0≤L)
    {ψ dψ : ℝ→ℝ} (cu : Continuous ψ) (hψ : ∀ x∈Icc 0 L, HasDerivAt ψ (dψ x) x) (hdψ : Continuous dψ) :
    ∃ C : ℝ, 0≤C ∧ ∀ p : ℂ, -(1/4:ℝ)≤p.im →
      |p.re| *‖∫ x in (0:ℝ)..L, rightJost g B p x*(ψ x:ℂ)‖ ≤ C := by
  obtain ⟨M,hM⟩ := outgoing_profile_tail hg (wallArgument_mem B 0).1.le (wallArgument_mem B 0).2
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hL⟩ cu.norm.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hL⟩ hdψ.norm.continuousOn
  let P := Real.exp L*(‖ψ L‖+‖ψ 0‖)+Real.exp L*‖dψ y‖*L
  let E := Real.exp L*max M 0*‖ψ z‖
  refine ⟨P+E*L,by dsimp [P,E]; positivity,?_⟩
  intro p hp
  have hpl : -(1/2:ℝ)<p.im := by linarith
  let e := plane p
  let f := fun x => rightJost g B p x
  let err := fun x => (f x-e x)*(ψ x:ℂ)
  have ce := plane_cont p
  let b : {w : ℂ // -(1/2:ℝ)<w.im} := ⟨p,hpl⟩
  have hdom : Continuous (fun x : ℝ => (b,x)) := continuous_const.prodMk continuous_id
  have cf := (jost_joint_strip hg B).comp hdom
  change Continuous f at cf
  have cψ := Complex.continuous_ofReal.comp cu
  have cerr : Continuous err := (cf.sub ce).mul cψ
  have hdecomp (x : ℝ) : f x*(ψ x:ℂ)=e x*(ψ x:ℂ)+err x := by dsimp [err]; ring
  have hsplit : (∫ x in (0:ℝ)..L, f x*(ψ x:ℂ))=(∫ x in (0:ℝ)..L,e x*(ψ x:ℂ))+
      ∫ x in (0:ℝ)..L,err x := by
    have hg' : (fun x => f x*(ψ x:ℂ))=(fun x => e x*(ψ x:ℂ)+err x) := funext hdecomp
    rw [hg']
    exact intervalIntegral.integral_add ((ce.mul cψ).intervalIntegrable 0 L) (cerr.intervalIntegrable 0 L)
  have errbound : |p.re| *‖∫ x in (0:ℝ)..L,err x‖ ≤ E*L := by
    rw [show |p.re|=‖(p.re:ℂ)‖ by simp,←norm_mul,←intervalIntegral.integral_const_mul]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=E) ?_).trans_eq
    · simp [abs_of_nonneg hL]
    intro x hx
    have hx' : x∈Icc 0 L := ⟨(uIoc_of_le hL ▸ hx).1.le,(uIoc_of_le hL ▸ hx).2⟩
    let w := (wallArgument B x:ℂ)
    have hw : ‖w‖≤wallArgument B 0 := by
      simpa [w,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wallArgument_mem B x).1] using
        (wallArgument_strictAnti B).antitone hx'.1
    have heq : f x-e x=e x*(profile g p w-1) := by dsimp [f,e,plane,rightJost,w]; ring
    dsimp only [err]
    rw [heq]; simp only [norm_mul,Complex.norm_real]; rw [Real.norm_eq_abs p.re]
    calc
      _ = ‖e x‖*(|p.re| *‖profile g p w-1‖)*‖ψ x‖ := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (plane_bound hpl.le hx') ((hM p w hpl.le hw).trans (le_max_left ..))
        (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le) (hz hx') (norm_nonneg _) (by positivity)
  change |p.re| *‖∫ x in (0:ℝ)..L,f x*(ψ x:ℂ)‖≤_
  rw [hsplit]
  calc
    _ ≤ |p.re| *(‖∫ x in (0:ℝ)..L,e x*(ψ x:ℂ)‖+‖∫ x in (0:ℝ)..L,err x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le ..) (abs_nonneg _)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (plane_projection_bound hL cu hψ hdψ p hpl.le (fun x hx => hy hx)) errbound

end ABCFormal.PoschlSeries
