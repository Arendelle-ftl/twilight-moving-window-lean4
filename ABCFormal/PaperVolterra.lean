import ABCFormal.MovingHighVolterra

/-! The factor on the right is the same exponential as in the wave estimate.
Using an integrating factor based at the observation point keeps this constant. -/
noncomputable section
namespace ABCFormal.MovingHigh
open Set Complex ProfileTransfer ProfileBasis ProfileModel

theorem outgoing_compare_sharp (B : Barrier) (q : ℝ) {p : ℂ} (hp : p ≠ 0)
    (hi : |p.im| ≤ 2) (u : State (fun t => q^2*B.U t) (p^2))
    {x : ℝ} (hx : x ∈ Icc 0 B.d) :
    ‖u.v x-I*p*u.y x‖ ≤ Real.exp (2*B.d) *
      (‖u.v 0‖+‖p‖*‖u.y 0‖ + (‖u.y 0‖+‖u.v 0‖/‖p‖)*B.K q) := by
  let A := ‖u.y 0‖ + ‖u.v 0‖ / ‖p‖
  let H := fun t : ℝ => exp (I*p*((t:ℂ)-x))
  let F := fun t => H t * (u.v t-I*p*u.y t)
  let G := fun t => Real.exp (2*x) * (‖u.v 0‖+‖p‖*‖u.y 0‖+A*v B.finite q t)
  have hb (t : ℝ) (ht : t ≤ x) : ‖H t‖ ≤ Real.exp (2*(x-t)) := by
    dsimp only [H]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [mul_re,mul_im,I_re,I_im,zero_mul,one_mul,zero_sub,zero_add,
      Complex.sub_re,Complex.sub_im,ofReal_re,ofReal_im,sub_self,mul_zero,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_right ((le_abs_self p.im).trans hi) (sub_nonneg.mpr ht)]
  have dF (t : ℝ) : HasDerivWithinAt F (H t * (((q^2*B.U t:ℝ):ℂ)*u.y t)) (Ici t) t := by
    have he := ((((hasDerivAt_id (t:ℂ)).sub_const (x:ℂ)).const_mul (I*p)).cexp).comp_ofReal
    apply (he.hasDerivWithinAt.mul ((u.dv t).sub ((u.dy t).const_mul (I*p)))).congr_deriv
    dsimp [H]
    linear_combination (norm:=ring) -(exp (I*p*((t:ℂ)-x))*p^2*u.y t)*Complex.I_sq
  have dG (t : ℝ) := (((v_right B.finite q t).const_mul A).const_add
    (‖u.v 0‖+‖p‖*‖u.y 0‖)).const_mul (Real.exp (2*x))
  have hi0 : ‖F 0‖ ≤ G 0 := by
    simp only [F,G,norm_mul,v_zero,mul_zero,add_zero]
    apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
    · simpa using hb 0 hx.1
    · simpa only [norm_mul,Complex.norm_I,one_mul] using norm_sub_le (u.v 0) (I*p*u.y 0)
  have hd (t : ℝ) (ht : t ∈ Ico 0 x) :
      ‖H t * (((q^2*B.U t:ℝ):ℂ)*u.y t)‖ ≤ Real.exp (2*x) * (A*(q^2*B.U t*c B.finite q t)) := by
    have ht' : t ∈ Icc 0 B.d := ⟨ht.1,ht.2.le.trans hx.2⟩
    have hV := mul_nonneg (sq_nonneg q) (B.nonneg t ht')
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg q),abs_of_nonneg (B.nonneg t ht')]
    have hy := wave_compare B q hp hi u t ht'
    have HH := mul_le_mul (hb t ht.2.le)
      (mul_le_mul_of_nonneg_left hy hV) (mul_nonneg hV (norm_nonneg _)) (Real.exp_pos _).le
    apply HH.trans_eq
    rw [show 2*x=2*(x-t)+2*t by ring,Real.exp_add]
    dsimp [A]; ring
  have cF : Continuous F := (show Continuous H by dsimp [H]; fun_prop).mul
    (u.cv.sub (continuous_const.mul u.cy))
  have cG : Continuous G := continuous_const.mul (continuous_const.add
    (continuous_const.mul (continuous_v B.finite q)))
  have Hx := image_norm_le_of_norm_deriv_right_le_deriv_boundary' cF.continuousOn
    (fun t _ => dF t) hi0 cG.continuousOn (fun t _ => dG t) hd (right_mem_Icc.mpr hx.1)
  simp only [F,H,G,sub_self,mul_zero,exp_zero,one_mul] at Hx
  have hv := (positive_monotone B.finite B.nonneg q).2.2.2 hx (right_mem_Icc.mpr B.width_pos.le) hx.2
  have hv0 := (positive_monotone B.finite B.nonneg q).2.1 x hx
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply Hx.trans
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hx.2]))
    (add_le_add_right (mul_le_mul_of_nonneg_left hv hA) _)
    (add_nonneg (by positivity) (mul_nonneg hA hv0)) (Real.exp_pos _).le

end ABCFormal.MovingHigh
