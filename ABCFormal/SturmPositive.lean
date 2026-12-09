import ABCFormal.Volterra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A positive sine comparison for the regular Dirichlet solution before
its first possible node. The phase shift keeps its denominator away from zero. -/
noncomputable section
namespace ABCFormal
open Set Real

private theorem grow_Icc {a b : ℝ} (hab : a≤b) {f df : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x∈Ico a b, HasDerivWithinAt f (df x) (Ici x) x)
    (hpos : ∀ x∈Ico a b, 0≤df x) : f a≤f b :=
  image_le_of_deriv_right_le_deriv_boundary (f:=fun _ => f a) (f':=fun _ => 0)
    (a:=a) (b:=b) continuousOn_const (fun _ _ => hasDerivWithinAt_const ..) le_rfl hc hd hpos
    (right_mem_Icc.mpr hab)

/-- For V≥0 the first zero is no earlier than π/p. -/
theorem dirichlet_positive_before_pi {V u v : ℝ→ℝ} {p R : ℝ} (hp : 0<p) (hR : 0<R)
    (hπ : p*R<Real.pi) (hV : ∀ x∈Icc 0 R, 0≤V x)
    (h : DirichletZeroSolution (fun x => V x-p^2) u v) : 0<u R := by
  classical
  let δ := (Real.pi-p*R)/2
  let s := fun x : ℝ => sin (p*x+δ)
  let d := fun x : ℝ => p*cos (p*x+δ)
  let W := fun x : ℝ => v x*s x-u x*d x
  let z := fun x : ℝ => (u x/s x)*W x
  have hs (x : ℝ) (hx : x∈Icc 0 R) : 0<s x := Real.sin_pos_of_pos_of_lt_pi
    (by dsimp [δ]; linarith [mul_nonneg hp.le hx.1])
    (by dsimp [δ]; nlinarith [mul_le_mul_of_nonneg_left hx.2 hp.le])
  have ds x : HasDerivAt s (d x) x := by
    simpa [s,d,mul_comm] using (((hasDerivAt_id x).const_mul p).add_const δ).sin
  have dd x : HasDerivAt d (-p^2*s x) x := by
    exact ((((hasDerivAt_id x).const_mul p).add_const δ).cos.const_mul p).congr_deriv (by dsimp [s];ring)
  have dc := continuous_iff_continuousAt.mpr (fun x => (dd x).continuousAt)
  have sc := continuous_iff_continuousAt.mpr (fun x => (ds x).continuousAt)
  have cu := h.u_cont.mono (show Icc 0 R ⊆ Ici 0 from Icc_subset_Ici_self)
  have cv := h.v_cont.mono (show Icc 0 R ⊆ Ici 0 from Icc_subset_Ici_self)
  have cW : ContinuousOn W (Icc 0 R) := (cv.mul sc.continuousOn).sub (cu.mul dc.continuousOn)
  have cz : ContinuousOn z (Icc 0 R) := (cu.div sc.continuousOn (fun x hx => (hs x hx).ne')).mul cW
  let dz := fun x => (W x/s x)^2+V x*u x^2
  have dW (x : ℝ) (hx : x∈Icc 0 R) : HasDerivWithinAt W (V x*u x*s x) (Ici x) x :=
    (((h.v_right x hx.1).mul (ds x).hasDerivWithinAt).sub
      ((h.u_right x hx.1).mul (dd x).hasDerivWithinAt)).congr_deriv (by ring)
  have hd (x : ℝ) (hx : x∈Icc 0 R) : HasDerivWithinAt z (dz x) (Ici x) x := by
    exact (((h.u_right x hx.1).div (ds x).hasDerivWithinAt (hs x hx).ne').mul (dW x hx)).congr_deriv
      (by dsimp [dz,W]; field_simp [(hs x hx).ne'])
  have hmon : MonotoneOn z (Icc 0 R) := by
    intro a ha b hb hab
    have sub : Icc a b ⊆ Icc 0 R := fun x hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
    exact grow_Icc hab (cz.mono sub) (fun x hx => hd x (sub ⟨hx.1,hx.2.le⟩)) (fun x hx =>
      add_nonneg (sq_nonneg _) (mul_nonneg (hV x (sub ⟨hx.1,hx.2.le⟩)) (sq_nonneg _)))
  have z0 : z 0=0 := by simp [z,h.u_zero]
  have w0 : W 0=s 0 := by simp [W,h.v_zero,h.u_zero]
  have h0 : 0∈Icc 0 R := ⟨le_rfl,hR.le⟩
  have zpos (y : ℝ) (hy : y∈Ioc 0 R) : 0<z y := by
    by_contra! hz
    have sub : Icc 0 y ⊆ Icc 0 R := fun x hx => ⟨hx.1,hx.2.trans hy.2⟩
    have hconst : HasDerivWithinAt z 0 (Icc 0 y) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Icc 0 y) (0:ℝ)).congr_of_mem (fun x hx =>
        le_antisymm ((hmon (sub hx) ⟨hy.1.le,hy.2⟩ hx.2).trans hz)
          (z0 ▸ hmon h0 (sub hx) hx.1)) (left_mem_Icc.mpr hy.1.le)
    have hun := uniqueDiffOn_Icc hy.1 0 (left_mem_Icc.mpr hy.1.le)
    have deq := (hd 0 h0).mono (show Icc 0 y ⊆ Ici 0 from Icc_subset_Ici_self)
    have he := deq.derivWithin hun |>.symm.trans (hconst.derivWithin hun)
    simp [dz,w0,h.u_zero,(hs 0 h0).ne'] at he
  have hWpos : 0<W R := by
    by_contra! hbad
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hR.le cW
      (show (0:ℝ)∈Icc (W R) (W 0) from ⟨hbad,w0 ▸ (hs 0 h0).le⟩)
    have hyne : y≠0 := by rintro rfl; linarith [hs 0 h0,w0]
    have hh := zpos y ⟨lt_of_le_of_ne hy.1 (Ne.symm hyne),hy.2⟩
    simp [z,he] at hh
  exact (div_pos_iff_of_pos_right (hs R (right_mem_Icc.mpr hR.le))).mp
    ((mul_pos_iff_of_pos_right hWpos).mp (zpos R ⟨hR,le_rfl⟩))

/-- Nonzero Dirichlet Cauchy data cannot vanish simultaneously at any later point. -/
theorem regular_data_ne_zero {V u v : ℝ→ℝ} (hV : Continuous V)
    (h : DirichletZeroSolution V u v) {R : ℝ} (hR : 0≤R) : u R≠0 ∨ v R≠0 := by
  classical
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 R) hV.continuousOn
  let K := M+1
  let Z := fun x => u x^2+v x^2
  let e := fun x : ℝ => exp (K*x)
  have de x : HasDerivAt e (K*e x) x := by simpa [e,mul_comm] using ((hasDerivAt_id x).const_mul K).exp
  have hc := continuous_iff_continuousAt.mpr (fun x => (de x).continuousAt)
  have hu := h.u_cont.mono (show Icc 0 R ⊆ Ici 0 from Icc_subset_Ici_self)
  have hv := h.v_cont.mono (show Icc 0 R ⊆ Ici 0 from Icc_subset_Ici_self)
  let dZ := fun x => 2*(1+V x)*u x*v x
  have hd (x : ℝ) (hx : x∈Icc 0 R) : HasDerivWithinAt Z (dZ x) (Ici x) x :=
    (((h.u_right x hx.1).pow 2).add ((h.v_right x hx.1).pow 2)).congr_deriv (by dsimp [dZ];ring)
  have H := grow_Icc hR (((hu.pow 2).add (hv.pow 2)).mul hc.continuousOn)
    (fun x hx => (hd x ⟨hx.1,hx.2.le⟩).mul (de x).hasDerivWithinAt) (fun x hx => by
      have hM' := hM x ⟨hx.1,hx.2.le⟩
      rw [Real.norm_eq_abs] at hM'
      have hb : |1+V x|≤K := (abs_add_le ..).trans (by rw [abs_one];dsimp [K];linarith)
      have hn := mul_le_mul_of_nonneg_right hb (abs_nonneg (2*u x*v x))
      have h2 : |2*u x*v x|≤Z x := abs_le.mpr ⟨by dsimp [Z];nlinarith [sq_nonneg (u x+v x)],
        by dsimp [Z];nlinarith [sq_nonneg (u x-v x)]⟩
      have hprod := mul_le_mul_of_nonneg_left h2 ((abs_nonneg _).trans hb)
      have hlo := neg_abs_le ((1+V x)*(2*u x*v x))
      rw [abs_mul] at hlo
      have hmain : 0≤dZ x+K*Z x := by dsimp [dZ];nlinarith only [hn,hprod,hlo]
      change 0≤dZ x*e x+Z x*(K*e x)
      nlinarith only [mul_nonneg hmain (exp_pos (K*x)).le])
  by_contra! h0
  norm_num [Z,e,h.u_zero,h.v_zero,h0.1,h0.2] at H

end ABCFormal
