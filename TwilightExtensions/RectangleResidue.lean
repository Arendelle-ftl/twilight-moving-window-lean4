import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# A reciprocal-pole integral on an actual finite rectangle

Mathlib's rectangle Cauchy theorem has no residue version at this version.
This file derives the missing scalar reciprocal-pole integral directly from
the fundamental theorem of calculus for two branches of the complex log.
-/

noncomputable section
set_option maxHeartbeats 1000000
namespace Twilight
open MeasureTheory Set Complex Filter
open scoped Interval Topology

private theorem affine_reciprocal_integral {a b : ℝ} (u v : ℂ)
    (hs : ∀ t : ℝ, t ∈ uIcc a b → u + (t : ℂ) * v ∈ slitPlane) :
    v * (∫ t : ℝ in a..b, (u + (t : ℂ) * v)⁻¹) =
      log (u + (b : ℂ) * v) - log (u + (a : ℂ) * v) := by
  have hder (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => log (u + (t : ℂ) * v))
        (v * (u + (t : ℂ) * v)⁻¹) t := by
    have h := ((((hasDerivAt_id (t : ℂ)).mul_const v).const_add u).clog (hs t ht)).comp_ofReal
    simpa only [id_eq, one_mul, div_eq_mul_inv] using h
  have hi : IntervalIntegrable (fun t : ℝ => v * (u + (t : ℂ) * v)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuous_const.continuousOn.mul
    apply (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀
    exact fun t ht => slitPlane_ne_zero (hs t ht)
  simpa only [intervalIntegral.integral_const_mul] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi

private theorem log_neg_of_im_pos {z : ℂ} (hi : 0 < z.im) :
    log (-z) = log z - (Real.pi : ℂ) * I := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hi]
  push_cast
  ring

private theorem log_neg_of_im_neg {z : ℂ} (hi : z.im < 0) :
    log (-z) = log z + (Real.pi : ℂ) * I := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hi]
  push_cast
  ring

/-- The counterclockwise reciprocal-pole integral is `2πi` for a point
strictly inside the finite axis-aligned rectangle. -/
theorem reciprocal_rectangle_integral {a b c d : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - p)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - p)⁻¹) +
      I * (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - p)⁻¹) -
      I * (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - p)⁻¹) =
      2 * (Real.pi : ℂ) * I := by
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  have hbottom := affine_reciprocal_integral (a := a) (b := b) ((c : ℂ) * I - p) 1
    (fun t ht => Or.inr (by
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, I_im, I_re, mul_one, mul_zero,
        add_zero, sub_ne_zero]
      linarith))
  have htop := affine_reciprocal_integral (a := a) (b := b) ((d : ℂ) * I - p) 1
    (fun t ht => Or.inr (by
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, I_im, I_re, mul_one, mul_zero,
        add_zero, sub_ne_zero]
      linarith))
  have hright := affine_reciprocal_integral (a := c) (b := d) ((b : ℂ) - p) I
    (fun t ht => Or.inl (by simpa using sub_pos.mpr hb))
  have hleft := affine_reciprocal_integral (a := c) (b := d) (p - (a : ℂ)) (-I)
    (fun t ht => Or.inl (by simpa using sub_pos.mpr ha))
  have hf (x y : ℝ) : (y : ℂ) * I - p + (x : ℂ) * 1 =
      (x : ℂ) + (y : ℂ) * I - p := by ring
  simp only [one_mul, hf] at hbottom htop
  have hr (y : ℝ) : (b : ℂ) - p + (y : ℂ) * I =
      (b : ℂ) + (y : ℂ) * I - p := by ring
  simp only [hr] at hright
  have hl (y : ℝ) : p - (a : ℂ) + (y : ℂ) * -I =
      -((a : ℂ) + (y : ℂ) * I - p) := by ring
  simp only [hl, inv_neg] at hleft
  rw [intervalIntegral.integral_neg] at hleft
  simp only [neg_mul_neg] at hleft
  have hlow : ((a : ℂ) + (c : ℂ) * I - p).im < 0 := by simpa using sub_neg.mpr hc
  have hhigh : 0 < ((a : ℂ) + (d : ℂ) * I - p).im := by simpa using sub_pos.mpr hd
  rw [log_neg_of_im_pos hhigh, log_neg_of_im_neg hlow] at hleft
  rw [hbottom, htop, hright, hleft]
  ring

section Banach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def rectangleIntegral (f : ℂ → E) (a b c d : ℝ) : E :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
    I • (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
    I • (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

structure RectangleIntegrable (f : ℂ → E) (a b c d : ℝ) : Prop where
  bottom : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume a b
  top : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume a b
  right : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume c d
  left : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume c d

omit [CompleteSpace E] in
theorem rectangleIntegral_add {f g : ℂ → E} {a b c d : ℝ}
    (hf : RectangleIntegrable f a b c d) (hg : RectangleIntegrable g a b c d) :
    rectangleIntegral (fun z => f z + g z) a b c d =
      rectangleIntegral f a b c d + rectangleIntegral g a b c d := by
  simp only [rectangleIntegral, intervalIntegral.integral_add hf.bottom hg.bottom,
    intervalIntegral.integral_add hf.top hg.top, intervalIntegral.integral_add hf.right hg.right,
    intervalIntegral.integral_add hf.left hg.left, smul_add]
  abel

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem rectangleIntegrable_of_edge_continuousAt {f : ℂ → E} {a b c d : ℝ}
    (hb : ∀ x ∈ uIcc a b, ContinuousAt f ((x : ℂ) + (c : ℂ) * I))
    (ht : ∀ x ∈ uIcc a b, ContinuousAt f ((x : ℂ) + (d : ℂ) * I))
    (hr : ∀ y ∈ uIcc c d, ContinuousAt f ((b : ℂ) + (y : ℂ) * I))
    (hl : ∀ y ∈ uIcc c d, ContinuousAt f ((a : ℂ) + (y : ℂ) * I)) :
    RectangleIntegrable f a b c d := by
  constructor
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    exact ((hb x hx).comp (f := fun t : ℝ => (t : ℂ) + (c : ℂ) * I) (x := x)
      (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    exact ((ht x hx).comp (f := fun t : ℝ => (t : ℂ) + (d : ℂ) * I) (x := x)
      (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
  · apply ContinuousOn.intervalIntegrable
    intro y hy
    exact ((hr y hy).comp (f := fun t : ℝ => (b : ℂ) + (t : ℂ) * I) (x := y) (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
  · apply ContinuousOn.intervalIntegrable
    intro y hy
    exact ((hl y hy).comp (f := fun t : ℝ => (a : ℂ) + (t : ℂ) * I) (x := y) (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt

omit [CompleteSpace E] in
theorem rectangleIntegral_eq_zero_of_continuousOn_of_differentiableOn
    {f : ℂ → E} {a b c d : ℝ}
    (hc : ContinuousOn f (uIcc a b ×ℂ uIcc c d))
    (hd : DifferentiableOn ℂ f (Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d))) :
    rectangleIntegral f a b c d = 0 := by
  simpa only [rectangleIntegral, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    add_zero, Complex.add_im, Complex.mul_im, zero_add, mul_one] using
    Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
      ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
      (by simpa using hc) (by simpa using hd)

omit [CompleteSpace E] in
theorem rectangleIntegral_congr {f g : ℂ → E} {a b c d : ℝ}
    (hb : ∀ x ∈ uIcc a b, f ((x : ℂ) + (c : ℂ) * I) = g ((x : ℂ) + (c : ℂ) * I))
    (ht : ∀ x ∈ uIcc a b, f ((x : ℂ) + (d : ℂ) * I) = g ((x : ℂ) + (d : ℂ) * I))
    (hr : ∀ y ∈ uIcc c d, f ((b : ℂ) + (y : ℂ) * I) = g ((b : ℂ) + (y : ℂ) * I))
    (hl : ∀ y ∈ uIcc c d, f ((a : ℂ) + (y : ℂ) * I) = g ((a : ℂ) + (y : ℂ) * I)) :
    rectangleIntegral f a b c d = rectangleIntegral g a b c d := by
  unfold rectangleIntegral
  rw [intervalIntegral.integral_congr hb, intervalIntegral.integral_congr ht,
    intervalIntegral.integral_congr hr, intervalIntegral.integral_congr hl]

/-- The scalar winding calculation gives the exact Banach-valued principal
part contribution, with no finite-dimensional reduction. -/
theorem principal_part_rectangleIntegral {a b c d : ℝ} {p : ℂ} (r : E)
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectangleIntegral (fun z : ℂ => (z - p)⁻¹ • r) a b c d =
      (2 * (Real.pi : ℂ) * I) • r := by
  simp only [rectangleIntegral, intervalIntegral.integral_smul_const, smul_smul]
  rw [← sub_smul, ← add_smul, ← sub_smul]
  rw [reciprocal_rectangle_integral ha hb hc hd]

end Banach

end Twilight
