import ABCFormal.PoschlCrest
import ABCFormal.PoschlTrial

/-! Sturm comparison of an open-barrier zero-energy regular solution with a
positive capped eigenfunction at energy λ. Both obey the same potential up to
the crest. The bound e^(λ B²) is subexponential for B=log(cq). -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries

theorem cap_interior_overlap {V u v ψ dψ : ℝ → ℝ}
    (hs : ABCFormal.DirichletZeroSolution V u v) (hV : ∀ x, 0 ≤ x → 0 ≤ V x)
    {E L B : ℝ} (hE : 0 < E) (hL : 0 ≤ L) (hLB : L ≤ B)
    (hψ0 : ψ 0 = 0) (hψ : ∀ x, 0 ≤ x → 0 ≤ ψ x)
    (hψd : ∀ x, 0 ≤ x → HasDerivAt ψ (dψ x) x)
    (hψdd : ∀ x ∈ Icc 0 B, HasDerivAt dψ ((V x - E)*ψ x) x)
    (hforb : ∀ x ∈ Icc L B, E ≤ V x) (hBC : dψ B ≤ 0) :
    (∫ x in (0:ℝ)..B, u x*ψ x) ≤ (∫ x in (0:ℝ)..L, u x*ψ x)*exp (E*B^2) ∧
    v B * ψ B - u B * dψ B = E*(∫ x in (0:ℝ)..B, u x*ψ x) := by
  let W := fun x => v x*ψ x-u x*dψ x
  have hB := hL.trans hLB
  have hu x (hx : 0 ≤ x) := hx.trans (hs.lower_bounds hV x hx).1
  have hv x (hx : 0 ≤ x) := zero_le_one.trans (hs.lower_bounds hV x hx).2
  have hψc : ContinuousOn ψ (Ici 0) := fun x hx => (hψd x hx).continuousAt.continuousWithinAt
  have hψc' : ContinuousOn dψ (Icc 0 B) := fun x hx => (hψdd x hx).continuousAt.continuousWithinAt
  have hW : ContinuousOn W (Icc 0 B) :=
    ((hs.v_cont.mono Icc_subset_Ici_self).mul (hψc.mono Icc_subset_Ici_self)).sub
      ((hs.u_cont.mono Icc_subset_Ici_self).mul hψc')
  have hdW (x : ℝ) (hx : x ∈ Icc 0 B) :
      HasDerivWithinAt W (E*(u x*ψ x)) (Ici x) x := by
    refine (((hs.v_right x hx.1).mul (hψd x hx.1).hasDerivWithinAt).sub
      ((hs.u_right x hx.1).mul (hψdd x hx).hasDerivWithinAt)).congr_deriv ?_
    ring
  have hrel (b : ℝ) (hb : b ∈ Icc 0 B) :
      W b = E*(∫ x in (0:ℝ)..b, u x*ψ x) := by
    have hsub : Icc 0 b ⊆ Icc 0 B := fun x hx => ⟨hx.1,hx.2.trans hb.2⟩
    have hi : IntervalIntegrable (fun x => E*(u x*ψ x)) volume 0 b := (continuousOn_const.mul ((hs.u_cont.mul hψc).mono (show Icc 0 b ⊆ Ici 0 from Icc_subset_Ici_self))).intervalIntegrable_of_Icc
      (μ:=volume) hb.1
    have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb.1 (hW.mono hsub)
      (fun x hx => (hdW x (hsub ⟨hx.1.le,hx.2.le⟩)).mono Ioi_subset_Ici_self) hi
    rw [intervalIntegral.integral_const_mul] at hh
    simpa [W,hψ0,hs.u_zero] using hh.symm
  have hdown (x : ℝ) (hx : x ∈ Icc L B) : dψ x ≤ 0 := by
    apply le_trans _ hBC
    apply image_le_of_deriv_right_le_deriv_boundary (f:=fun _ => dψ x) (f':=fun _ => 0) (a:=x) (b:=B)
      continuousOn_const (fun y _ => hasDerivWithinAt_const ..) le_rfl
      (hψc'.mono (fun y hy => ⟨(hL.trans hx.1).trans hy.1,hy.2⟩))
      (fun y hy => (hψdd y ⟨(hL.trans hx.1).trans hy.1,hy.2.le⟩).hasDerivWithinAt)
      (fun y hy => mul_nonneg (sub_nonneg.mpr (hforb y ⟨hx.1.trans hy.1,hy.2.le⟩))
        (hψ y ((hL.trans hx.1).trans hy.1))) (right_mem_Icc.mpr hx.2)
  have hconv (x : ℝ) (hx : 0 ≤ x) : u x ≤ x*v x := by
    let f := fun z => z*v z-u z
    have hfc : ContinuousOn f (Icc 0 x) :=
      (continuousOn_id.mul (hs.v_cont.mono Icc_subset_Ici_self)).sub (hs.u_cont.mono Icc_subset_Ici_self)
    have hd (z : ℝ) (hz : z ∈ Ico 0 x) : HasDerivWithinAt f (z*(V z*u z)) (Ici z) z :=
      (((hasDerivWithinAt_id z (Ici z)).mul (hs.v_right z hz.1)).sub
        (hs.u_right z hz.1)).congr_deriv (by simp only [id_eq]; ring)
    have hh := image_le_of_deriv_right_le_deriv_boundary (f:=fun _ => 0) (f':=fun _ => 0) (a:=0) (b:=x)
      continuousOn_const (fun y _ => hasDerivWithinAt_const ..) (by simp [f,hs.u_zero] : 0≤f 0)
      hfc hd (fun y hy => mul_nonneg hy.1 (mul_nonneg (hV y hy.1) (hu y hy.1))) (right_mem_Icc.mpr hx)
    exact sub_nonneg.mp hh
  have hWbound (x : ℝ) (hx : x ∈ Icc L B) : u x*ψ x ≤ B*W x := by
    have hx0 := hL.trans hx.1
    have h1 := (hconv x hx0).trans (mul_le_mul_of_nonneg_right hx.2 (hv x hx0))
    have h2 := mul_le_mul_of_nonneg_right h1 (hψ x hx0)
    have h3 : v x*ψ x ≤ W x := by dsimp [W]; linarith [mul_nonpos_of_nonneg_of_nonpos (hu x hx0) (hdown x hx)]
    exact h2.trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h3 hB))
  let e := fun x : ℝ => exp (-(E*B*x))
  have de (x : ℝ) : HasDerivAt e (-(E*B)*e x) x := by
    simpa [e,mul_comm] using (((hasDerivAt_id x).const_mul (E*B)).neg.exp)
  have sub : Icc L B ⊆ Icc 0 B := fun x hx => ⟨hL.trans hx.1,hx.2⟩
  have hec : ContinuousOn e (Icc L B) := fun x _ => (de x).continuousAt.continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ Ico L B) : HasDerivWithinAt (fun y => -(W y*e y))
      (E*e x*(B*W x-u x*ψ x)) (Ici x) x := by
    refine (((hdW x (sub ⟨hx.1,hx.2.le⟩)).mul (de x).hasDerivWithinAt).neg).congr_deriv ?_
    ring
  have hgr := image_le_of_deriv_right_le_deriv_boundary (f:=fun _ => -(W L*e L)) (f':=fun _ => 0)
    (a:=L) (b:=B) continuousOn_const (fun y _ => hasDerivWithinAt_const ..) le_rfl
    (((hW.mono sub).mul hec).neg) hd
    (fun y hy => mul_nonneg (mul_nonneg hE.le (exp_pos _).le) (sub_nonneg.mpr (hWbound y ⟨hy.1,hy.2.le⟩)))
    (right_mem_Icc.mpr hLB)
  have hposL : 0 ≤ W L := by
    rw [hrel L ⟨hL,hLB⟩]
    exact mul_nonneg hE.le (intervalIntegral.integral_nonneg hL (fun y hy => mul_nonneg (hu y hy.1) (hψ y hy.1)))
  have hle1 : e L ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg (mul_nonneg hE.le hB) hL])
  have hstep : W B*e B ≤ W L := (neg_le_neg_iff.mp hgr).trans (mul_le_of_le_one_right hposL hle1)
  have hfinal : W B ≤ W L * exp (E*B^2) := by
    have h := mul_le_mul_of_nonneg_right hstep (exp_pos (E*B^2)).le
    simpa only [e,mul_assoc, ← Real.exp_add,show -(E*(B*B))+E*B^2=0 by ring,exp_zero,mul_one] using h
  have hLrel := hrel L ⟨hL,hLB⟩
  have hBrel := hrel B ⟨hB,le_rfl⟩
  refine ⟨?_,hBrel⟩
  rw [hLrel,hBrel,mul_assoc] at hfinal
  exact le_of_mul_le_mul_left hfinal hE

end ABCFormal.PoschlSeries
