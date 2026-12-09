import ABCFormal.ProfileModel
import Twilight.MiddleStrip

/-! Uniform comparison of finite-barrier waves with the real zero-energy Neumann
column, including the jumps of a piecewise-continuous potential. -/
noncomputable section
namespace ABCFormal.MovingHigh
open Set Complex ProfileTransfer ProfileBasis ProfileModel

private theorem waveBounds {p : ℂ} (hp : p ≠ 0) (hi : |p.im| ≤ 2)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖cos (p*s)‖ ≤ Real.exp (2*s) ∧ ‖sin (p*s)‖ ≤ Real.exp (2*s) ∧
    ‖sin (p*s)/p‖ ≤ s*Real.exp (2*s) := by
  have hi' : |(p*(s:ℂ)).im| ≤ 2*s := by
    simpa [Complex.mul_im,abs_mul,abs_of_nonneg hs] using mul_le_mul_of_nonneg_right hi hs
  have he := Real.exp_le_exp.mpr hi'
  refine ⟨(Twilight.norm_cos_le_exp_abs_im _).trans he,
    (Twilight.norm_sin_le_exp_abs_im _).trans he,?_⟩
  have h : ‖sin (p*s)‖ ≤ ‖p*(s:ℂ)‖*Real.exp |(p*(s:ℂ)).im| := by
    simpa [Complex.sinh_mul_I,norm_mul] using Twilight.norm_sinh_le_norm_mul_exp_abs_re (p*s*I)
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hp)]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at h
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg p) hs)])

private def propagated {V : ℝ → ℝ} {p : ℂ} (u : State V (p^2)) (x t : ℝ) : ℂ :=
  u.y t*cos (p*((x:ℂ)-t)) + u.v t*(sin (p*((x:ℂ)-t))/p)

private theorem propagated_cont {V : ℝ → ℝ} {p : ℂ} (u : State V (p^2)) (x : ℝ) :
    Continuous (propagated u x) := by
  unfold propagated
  exact (u.cy.mul (by fun_prop)).add (u.cv.mul (by fun_prop))

private theorem propagated_right {V : ℝ → ℝ} {p : ℂ} (hp : p ≠ 0) (u : State V (p^2))
    (x t : ℝ) : HasDerivWithinAt (propagated u x)
      ((V t:ℂ)*u.y t*(sin (p*((x:ℂ)-t))/p)) (Ici t) t := by
  have h := ((hasDerivAt_id (t:ℂ)).const_sub (x:ℂ)).const_mul p
  have hc := ((Complex.hasDerivAt_cos _).comp (t:ℂ) h).comp_ofReal
  have hs := (((Complex.hasDerivAt_sin _).comp (t:ℂ) h).div_const p).comp_ofReal
  apply (((u.dy t).mul hc.hasDerivWithinAt).add ((u.dv t).mul hs.hasDerivWithinAt)).congr_deriv
  dsimp; field_simp; ring

/-- This is a bound on the solution of the spatial equation for every momentum
in a fixed strip, independently of the height. -/
theorem wave_compare (B : Barrier) (q : ℝ) {p : ℂ} (hp : p ≠ 0) (hi : |p.im| ≤ 2)
    (u : State (fun t => q^2*B.U t) (p^2)) :
    ∀ x ∈ Icc 0 B.d, ‖u.y x‖ ≤
      (‖u.y 0‖+‖u.v 0‖/‖p‖)*Real.exp (2*x)*c B.finite q x := by
  let A := ‖u.y 0‖+‖u.v 0‖/‖p‖
  let E := fun t : ℝ => Real.exp (2*t)
  let C := c B.finite q
  let D := v B.finite q
  have hC := (positive_monotone B.finite B.nonneg q).1
  have hc (t : ℝ) (ht : t∈Icc 0 B.d) : 0<C t := lt_of_lt_of_le zero_lt_one (hC _ ht)
  let ratio := fun t => ‖u.y t‖ / (E t*C t)
  have cR : ContinuousOn ratio (Icc 0 B.d) :=
    u.cy.norm.continuousOn.div
      ((show Continuous E by dsimp [E]; fun_prop).mul (continuous_c B.finite q)).continuousOn
      (fun t ht => (mul_pos (Real.exp_pos _) (hc t ht)).ne')
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0,left_mem_Icc.mpr B.width_pos.le⟩ cR
  let m := ratio x
  have hm0 : 0≤m := div_nonneg (norm_nonneg _) (mul_pos (Real.exp_pos _) (hc x hx)).le
  have hu (t : ℝ) (ht : t∈Icc 0 B.d) : ‖u.y t‖ ≤ m*(E t*C t) :=
    (div_le_iff₀ (mul_pos (Real.exp_pos _) (hc t ht))).mp (hm ht)
  let G := fun t => E x*(A+m*(C t + (x-t)*D t - 1))
  have hg (t : ℝ) : HasDerivWithinAt G
      (E x*m*((x-t)*(q^2*B.U t)*C t)) (Ici t) t := by
    have H := (((c_right B.finite q t).add (((hasDerivAt_id t).const_sub x).hasDerivWithinAt.mul
      (v_right B.finite q t))).sub_const 1).const_mul m
    apply ((H.const_add A).const_mul (E x)).congr_deriv
    dsimp [C,D];ring
  have cG : Continuous G := by
    exact continuous_const.mul (continuous_const.add (continuous_const.mul
      (((continuous_c B.finite q).add ((continuous_const.sub continuous_id).mul (continuous_v B.finite q))).sub continuous_const)))
  have hinit : ‖propagated u x 0‖ ≤ G 0 := by
    have h := waveBounds hp hi hx.1
    simp only [propagated,Complex.ofReal_zero,sub_zero]
    refine (norm_add_le ..).trans ?_
    simp only [norm_mul,norm_div]
    have h1 := mul_le_mul_of_nonneg_left h.1 (norm_nonneg (u.y 0))
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h.2.1 (norm_nonneg p)) (norm_nonneg (u.v 0))
    dsimp [G,E,A,C,D]
    rw [c_zero,v_zero]; ring_nf at h1 h2 ⊢; linarith
  have hb (t : ℝ) (ht : t∈Ico 0 x) :
      ‖((q^2*B.U t:ℝ):ℂ)*u.y t*(sin (p*((x:ℂ)-t))/p)‖ ≤
        E x*m*((x-t)*(q^2*B.U t)*C t) := by
    have ht' : t∈Icc 0 B.d := ⟨ht.1,ht.2.le.trans hx.2⟩
    have hV := mul_nonneg (sq_nonneg q) (B.nonneg t ht')
    have hK := (waveBounds hp hi (sub_nonneg.mpr ht.2.le)).2.2
    rw [Complex.ofReal_sub] at hK
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hV]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hu t ht') hV) hK (norm_nonneg _)
      (mul_nonneg hV (mul_nonneg hm0 (mul_pos (Real.exp_pos _) (hc t ht')).le))).trans_eq ?_
    dsimp [E]
    rw [show 2*x=2*t+2*(x-t) by ring,Real.exp_add]
    ring
  have H := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (propagated_cont u x).continuousOn
    (fun t _ => propagated_right hp u x t) hinit cG.continuousOn (fun t _ => hg t) hb
    (right_mem_Icc.mpr hx.1)
  simp only [propagated,sub_self,mul_zero,Complex.cos_zero,Complex.sin_zero,zero_div,
    add_zero,mul_one] at H
  change ‖u.y x‖ ≤ E x*(A+m*(C x+(x-x)*D x-1)) at H
  rw [sub_self,zero_mul,add_zero] at H
  have hid : m*(E x*C x)=‖u.y x‖ := div_mul_cancel₀ _ (mul_pos (Real.exp_pos _) (hc x hx)).ne'
  have hmA : m≤A := by
    apply le_of_mul_le_mul_left (a:=E x) _ (Real.exp_pos _); linarith only [show
      E x*m ≤ E x*A by nlinarith only [H,hid]]
  intro t ht
  exact (hu t ht).trans ((mul_le_mul_of_nonneg_right hmA
    (mul_pos (Real.exp_pos _) (hc t ht)).le).trans_eq (by ring))

private def osc (p : ℂ) (t : ℝ) := Complex.exp (I*p*t)
private theorem osc_bound {p : ℂ} (hi : |p.im|≤2) {t : ℝ} (ht : 0≤t) :
    ‖osc p t‖≤Real.exp (2*t) := by
  rw [osc,Complex.norm_exp]; apply Real.exp_le_exp.mpr
  simpa [Complex.mul_re,Complex.mul_im] using
    mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hi) ht

/-- A travelling wave combination has a uniform bound with the *first*
zero-energy slope. This retains the inverse-momentum gain used at high energy. -/
theorem outgoing_compare (B : Barrier) (q : ℝ) {p : ℂ} (hp : p ≠ 0) (hi : |p.im| ≤ 2)
    (u : State (fun t => q^2*B.U t) (p^2)) {x : ℝ} (hx : x ∈ Icc 0 B.d) :
    ‖u.v x-I*p*u.y x‖ ≤ Real.exp (6*B.d) *
      (‖u.v 0‖+‖p‖*‖u.y 0‖ + (‖u.y 0‖+‖u.v 0‖/‖p‖)*B.K q) := by
  let A := ‖u.y 0‖+‖u.v 0‖/‖p‖
  let E := Real.exp (2*B.d)
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by linarith [B.width_pos])
  have hE0 : 0≤E := (Real.exp_pos _).le
  have hA : 0≤A := by dsimp [A]; positivity
  let F := fun t => osc p t*(u.v t-I*p*u.y t)
  let G := fun t => ‖u.v 0‖+‖p‖*‖u.y 0‖ + E^2*A*v B.finite q t
  have cF : Continuous F := by
    exact (show Continuous (osc p) from Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul (u.cv.sub (continuous_const.mul u.cy))
  have cG : Continuous G := continuous_const.add (continuous_const.mul (continuous_v B.finite q))
  have hf (t : ℝ) : HasDerivWithinAt F (osc p t*(((q^2*B.U t:ℝ):ℂ)*u.y t)) (Ici t) t := by
    have h := (((hasDerivAt_id (t:ℂ)).const_mul (I*p)).cexp).comp_ofReal
    apply (h.hasDerivWithinAt.mul ((u.dv t).sub ((u.dy t).const_mul (I*p)))).congr_deriv
    dsimp [osc]; linear_combination (norm:=ring) -(exp (I*p*t)*p^2*u.y t)*Complex.I_sq
  have hg (t : ℝ) := ((v_right B.finite q t).const_mul (E^2*A)).const_add
    (‖u.v 0‖+‖p‖*‖u.y 0‖)
  have he (t : ℝ) (ht : t∈Icc 0 B.d) : Real.exp (2*t) ≤ E :=
    Real.exp_le_exp.mpr (by linarith [ht.2])
  have h0 : ‖F 0‖ ≤ G 0 := by
    simp only [F,G,osc,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,v_zero,add_zero]
    simpa only [norm_mul,Complex.norm_I,one_mul] using norm_sub_le (u.v 0) (I*p*u.y 0)
  have hb (t : ℝ) (ht : t∈Ico 0 B.d) :
      ‖osc p t*(((q^2*B.U t:ℝ):ℂ)*u.y t)‖ ≤ 0 + E^2*A*(q^2*B.U t*c B.finite q t) := by
    have ht' : t∈Icc 0 B.d := ⟨ht.1,ht.2.le⟩
    have hV := mul_nonneg (sq_nonneg q) (B.nonneg t ht')
    have hc := (positive_monotone B.finite B.nonneg q).1 t ht'
    have hy := (wave_compare B q hp hi u t ht').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he t ht') hA) (by linarith : 0≤c B.finite q t))
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hV,zero_add]
    change ‖u.y t‖ ≤ A*E*c B.finite q t at hy
    exact (mul_le_mul ((osc_bound hi ht.1).trans (he t ht'))
      (mul_le_mul_of_nonneg_left hy hV) (mul_nonneg hV (norm_nonneg _)) hE0).trans_eq (by ring)
  have H := image_norm_le_of_norm_deriv_right_le_deriv_boundary' cF.continuousOn
    (fun t _ => hf t) h0 cG.continuousOn (fun t _ => hg t) (fun t ht => by simpa using hb t ht) hx
  have inv : osc (-p) x*F x = u.v x-I*p*u.y x := by
    dsimp [F,osc];rw [← mul_assoc,← Complex.exp_add,show I*(-p)*(x:ℂ)+I*p*x=0 by ring,Complex.exp_zero,one_mul]
  rw [← inv,norm_mul]
  apply (mul_le_mul ((osc_bound (p:=-p) (by simpa using hi) hx.1).trans (he x hx)) H (norm_nonneg _) hE0).trans
  have hv := (positive_monotone B.finite B.nonneg q).2.2.2 hx (right_mem_Icc.mpr B.width_pos.le) hx.2
  have hnorm : 0≤‖u.v 0‖+‖p‖*‖u.y 0‖ := by positivity
  have hE2 : 1≤E^2 := by nlinarith [sq_nonneg (E-1)]
  have hbig := mul_le_mul_of_nonneg_right hE2 hnorm
  have hKv := mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg E) hA)
  have hExp : Real.exp (6*B.d)=E*E^2 := by dsimp [E];rw [←Real.exp_nat_mul,←Real.exp_add];congr 1;push_cast;ring
  rw [hExp]; change E*(_+E^2*A*v B.finite q x) ≤ E*E^2*(_+A*v B.finite q B.d)
  rw [mul_assoc E (E^2)]; apply mul_le_mul_of_nonneg_left _ hE0; nlinarith only [hbig,hKv]

end ABCFormal.MovingHigh
