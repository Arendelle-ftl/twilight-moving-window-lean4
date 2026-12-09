import ABCFormal.ProfilePositiveThreshold
import ABCFormal.ProfileWallColumn

/-! The exact physical-sheet Jost function has no zeros for a finite repulsive
profile. The complex flux has a single sign for all nonzero momenta in the
closed upper half-plane, including the imaginary axis. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Set Complex ProfileTransfer ProfileBasis ProfileEndpoint ProfileWall
open scoped ComplexConjugate

private def current {V : ℝ→ℝ} {p : ℂ} (u : State V (p^2)) (x : ℝ) : ℝ :=
  (conj p * (conj (u.y x)*u.v x)).im

private theorem current_deriv {V : ℝ→ℝ} {p : ℂ} (u : State V (p^2)) (x : ℝ) :
    HasDerivWithinAt (current u)
      (-(p.im*(normSq (u.v x)+(V x+normSq p)*normSq (u.y x)))) (Ici x) x := by
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x (u.dy x)
  have h' := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x
    ((h.mul (u.dv x)).const_mul (conj p))
  apply h'.congr_deriv
  simp only [Function.comp_apply,Complex.imCLM_apply,Complex.conjCLE_apply,ContinuousLinearEquiv.coe_coe,
    Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.conj_im,Complex.conj_re,Complex.ofReal_im,Complex.ofReal_re,pow_two,Complex.normSq_apply]
  ring

theorem jost_physical_ne_zero (B : ProfileModel.Barrier) (q : ℝ) {p : ℂ} (hi : 0≤p.im) :
    B.jost q p ≠ 0 := by
  by_cases hp : p=0
  · rw [hp,B.jost_zero];exact Complex.ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  let d := B.a+B.d
  let V := ProfileWall.potential B.U B.a q
  let u : State V (p^2) := state (ProfileWall.regular B.finite B.a q) (p^2)
  have hd : 0≤d := (add_pos B.well_pos B.width_pos).le
  have hV (x : ℝ) (hx : x∈Icc 0 d) : 0≤V x := by
    dsimp [V,ProfileWall.potential]
    split_ifs with h
    · exact mul_nonneg (sq_nonneg q) (B.nonneg _ ⟨sub_nonneg.mpr h,by dsimp [d] at hx;linarith [hx.2]⟩)
    · exact le_rfl
  have H : MonotoneOn (fun x => -current u x) (Icc 0 d) := by
    apply growth_mono (by
      unfold current
      exact (Complex.continuous_im.comp (continuous_const.mul
        ((Complex.continuous_conj.comp u.cy).mul u.cv))).neg.continuousOn)
      (fun x _ => (current_deriv u x).neg)
    intro x hx
    simp only [neg_neg]
    exact mul_nonneg hi (add_nonneg (normSq_nonneg _) (mul_nonneg
      (add_nonneg (hV _ ⟨hx.1,hx.2.le⟩) (normSq_nonneg _)) (normSq_nonneg _)))
  have H0 := (ProfileWall.regular_wall B.finite B.well_pos q (p^2)).1
  change u.y 0=0 at H0
  have Hu : current u d≤0 := by
    have h := H (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd) hd
    simpa only [current,H0,map_zero,zero_mul,mul_zero,Complex.zero_im,neg_zero,neg_nonneg] using h
  let f := neumann B.finite q
  let g := dirichlet B.finite q
  have Hexit := ProfileWall.regular_exit B.finite B.a B.width_pos.le q (p^2)
  change u.y d=exitY f g B.a B.d (p^2) ∧ u.v d=exitD f g B.a B.d (p^2) at Hexit
  intro hF
  change exitD f g B.a B.d (p^2)-I*p*exitY f g B.a B.d (p^2)=0 at hF
  have hbd : u.v d=I*p*u.y d := by rw [Hexit.1,Hexit.2]; exact sub_eq_zero.mp hF
  have hne : u.y d ≠ 0 := by
    intro hy
    have hy' := Hexit.1.symm.trans hy
    have hv : u.v d=0 := by rw [hbd,hy,mul_zero]
    have hv' := Hexit.2.symm.trans hv
    have hw := slope_wedge f g B.a B.d p (B.real_transfer.det q p)
    simp only [ProfileEndpoint.jost,neg_sq,hy',hv',mul_zero,sub_self] at hw
    exact (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hp) hw.symm
  have hval : current u d=normSq p*normSq (u.y d) := by
    unfold current;rw [hbd]
    have he : conj p*(conj (u.y d)*(I*p*u.y d)) =
        I*((normSq p:ℂ)*(normSq (u.y d):ℂ)) := by
      rw [Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self];ring
    rw [he]; simp [Complex.mul_im,Complex.mul_re]
  rw [hval] at Hu
  exact (not_le_of_gt (mul_pos (Complex.normSq_pos.mpr hp) (Complex.normSq_pos.mpr hne))) Hu

end ABCFormal.ProfileModel.Barrier
