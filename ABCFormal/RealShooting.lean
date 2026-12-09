import ABCFormal.CompactPrepared
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Real-energy Sturm shooting for the canonical half-line transfer matrix. -/
noncomputable section
namespace ABCFormal.Compact.Transfer
open Set Real MeasureTheory Complex
open scoped Topology Interval
variable {V : ℝ → ℝ} (T : Compact.Transfer V)

def shoot (E x : ℝ) := (T.s E x).re
def slope (E x : ℝ) := (T.ds E x).re

theorem shoot_initial (E : ℝ) : T.shoot E 0=0 ∧ T.slope E 0=1 := by
  simp [shoot,slope,(T.initial E).1,(T.initial E).2.1]

theorem shoot_ode (E x : ℝ) : HasDerivAt (T.shoot E) (T.slope E x) x ∧
    HasDerivAt (T.slope E) ((V x-E)*T.shoot E x) x := by
  refine ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (T.ode E x).1,?_⟩
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (T.ode E x).2.1).congr_deriv
  simp [shoot,← Complex.ofReal_sub]

private theorem constWr {a f df g dg : ℝ→ℝ} (x : ℝ)
    (hf : ∀ y, HasDerivAt f (df y) y ∧ HasDerivAt df (a y*f y) y)
    (hg : ∀ y, HasDerivAt g (dg y) y ∧ HasDerivAt dg (a y*g y) y) :
    f x*dg x-df x*g x = f 0*dg 0-df 0*g 0 := by
  let W := fun y => f y*dg y-df y*g y
  have h (y : ℝ) : HasDerivAt W 0 y := (((hf y).1.mul (hg y).2).sub
    ((hf y).2.mul (hg y).1)).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x 0

private theorem real_companion (E x : ℝ) :
    HasDerivAt (fun y => (T.c E y).re) (T.dc E x).re x ∧
    HasDerivAt (fun y => (T.dc E y).re) ((V x-E)*(T.c E x).re) x := by
  refine ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (T.ode E x).2.2.1,?_⟩
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (T.ode E x).2.2.2).congr_deriv
  simp [← Complex.ofReal_sub]

theorem shoot_wronskian (E x : ℝ) :
    (T.c E x).re*T.slope E x-(T.dc E x).re*T.shoot E x = 1 := by
  have h := constWr x (T.real_companion E) (T.shoot_ode E)
  obtain ⟨h0,h1,h2,h3⟩ := T.initial E
  simpa [h0,h1,h2,h3,shoot,slope] using h

theorem shoot_real (E x : ℝ) : (T.s E x).im=0 ∧ (T.ds E x).im=0 := by
  let u := fun y => (T.s E y).im
  let d := fun y => (T.ds E y).im
  have hi (y : ℝ) : HasDerivAt u (d y) y ∧ HasDerivAt d ((V y-E)*u y) y := by
    refine ⟨Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (T.ode E y).1,?_⟩
    apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (T.ode E y).2.1).congr_deriv
    simp [u,← Complex.ofReal_sub]
  have h := constWr x (T.shoot_ode E) hi
  have h' := constWr x (T.real_companion E) hi
  have hW := T.shoot_wronskian E x
  obtain ⟨h0,h1,h2,h3⟩ := T.initial E
  have h4 : T.shoot E x*d x - T.slope E x*u x = 0 := by simpa [u,d,h0,h1] using h
  have h5 : (T.c E x).re*d x-(T.dc E x).re*u x = 0 := by simpa [u,d,h0,h1] using h'
  change u x=0 ∧ d x=0
  constructor
  · linear_combination -(T.c E x).re*h4 + (T.shoot E x)*h5 - u x*hW
  · linear_combination -(T.dc E x).re*h4 + (T.slope E x)*h5 - d x*hW

theorem shoot_nondegenerate (E x : ℝ) (h : T.shoot E x=0) : T.slope E x ≠ 0 := by
  intro h'
  simpa [h,h'] using T.shoot_wronskian E x

theorem shoot_joint : Continuous (fun t : ℝ×ℝ => T.shoot t.1 t.2) :=
  Complex.continuous_re.comp (T.joint.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd))

theorem canonical_slope_joint (hV : Continuous V) :
    Continuous (fun t : ℝ×ℝ => (Compact.canonicalTransfer hV).slope t.1 t.2) := by
  change Continuous (fun t : ℝ×ℝ => (ABCFormal.regularTransfer V (t.1 : ℂ) t.2).2.re)
  have coord : Continuous (fun t : ℝ×ℝ => ((t.1 : ℂ), t.2)) :=
    (Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd
  exact Complex.continuous_re.comp (((ABCFormal.regularTransfer_continuous hV).comp coord).snd)

/-- The first zero is at most one when the squared local wave number is at least π². -/
theorem sine_crossing {E : ℝ} (hE : ∀ x∈Icc 0 1, V x+Real.pi^2 ≤ E) :
    ∃ x∈Ioc (0:ℝ) 1, T.shoot E x ≤ 0 := by
  by_contra! hp
  let k := Real.pi
  let s := fun x : ℝ => Real.sin (k*x)
  let d := fun x : ℝ => k*Real.cos (k*x)
  let W := fun x => T.slope E x*s x - T.shoot E x*d x
  have hs (x : ℝ) : HasDerivAt s (d x) x := by
    simpa [s,d,mul_comm] using ((hasDerivAt_id x).const_mul k).sin
  have hd (x : ℝ) : HasDerivAt d (-(k^2)*s x) x :=
    (((hasDerivAt_id x).const_mul k).cos.const_mul k).congr_deriv (by dsimp [s];ring)
  have hw (x : ℝ) : HasDerivAt W ((V x + k^2-E)*T.shoot E x*s x) x :=
    ((((T.shoot_ode E x).2.mul (hs x)).sub ((T.shoot_ode E x).1.mul (hd x)))).congr_deriv (by ring)
  have hπ := Real.pi_pos
  have hW : W 1 ≤ W 0 := by
    apply image_le_of_deriv_right_le_deriv_boundary (f:=W) (f':=fun x => (V x+k^2-E)*T.shoot E x*s x)
      (a:=0) (b:=1) (fun x _ => (hw x).continuousAt.continuousWithinAt)
      (fun x _ => (hw x).hasDerivWithinAt) (B:=fun _ => W 0) (B':=fun _ => 0)
      le_rfl continuousOn_const (fun _ _ => hasDerivWithinAt_const ..) _ (right_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1))
    intro x hx
    have hu : 0 ≤ T.shoot E x := by
      rcases hx.1.eq_or_lt with e|e
      · rw [← e,(T.shoot_initial E).1]
      · exact (hp x ⟨e,hx.2.le⟩).le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hE x ⟨hx.1,hx.2.le⟩)) hu) (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg hπ.le hx.1) (by dsimp [k]; nlinarith [mul_le_mul_of_nonneg_left hx.2.le hπ.le]))
  have hh := hp 1 (by constructor <;> norm_num)
  simp [W,s,d,k,(T.shoot_initial E).1] at hW
  nlinarith [mul_pos hπ hh]
end ABCFormal.Compact.Transfer
