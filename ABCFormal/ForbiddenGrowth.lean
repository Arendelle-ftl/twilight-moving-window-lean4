import Twilight.ResonanceLocation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv

/-! Lower action bound for a complex-energy solution propagated inward from
a forbidden-region launch. Its modulus satisfies a real comparison inequality. -/
noncomputable section
namespace ABCFormal.Forbidden
open Set Complex Real

private def N (f : ℝ → ℂ) (x : ℝ) := Complex.normSq (f x)
private def M (f v : ℝ → ℂ) (x : ℝ) := (star (f x)*v x).re
private def dM (f v : ℝ → ℂ) (V : ℝ → ℝ) (z : ℂ) (x : ℝ) :=
  Complex.normSq (v x)+(V x-z.re)*N f x
private def radius (f : ℝ → ℂ) (x : ℝ) := Real.sqrt (N f x)
private def slope (f v : ℝ → ℂ) (x : ℝ) := M f v x / radius f x
private theorem radius_eq (f : ℝ → ℂ) (x : ℝ) : radius f x = ‖f x‖ := by
  rw [radius,N,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

private theorem deriv_N {f v : ℝ → ℂ} {x : ℝ} (hf : HasDerivAt f (v x) x) :
    HasDerivAt (N f) (2*M f v x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf.star.mul hf)
  have e (a : ℂ) : (star a*a).re = Complex.normSq a := by
    simp [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  convert h using 1
  · funext y
    exact (e _).symm
  · simp [M, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

private theorem deriv_M {f v : ℝ → ℂ} {V : ℝ → ℝ} {z : ℂ} {x : ℝ}
    (hf : HasDerivAt f (v x) x) (hv : HasDerivAt v (((V x:ℂ)-z)*f x) x) :
    HasDerivAt (M f v) (dM f v V z x) x := by
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf.star.mul hv)).congr_deriv ?_
  simp [dM,N,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  ring

private theorem cauchy (f v : ℝ → ℂ) (x : ℝ) :
    M f v x ^ 2 ≤ Complex.normSq (v x)*N f x := by
  simp only [M,N,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  nlinarith only [sq_nonneg ((f x).re * (v x).im - (f x).im * (v x).re)]

private theorem radius_deriv {f v : ℝ → ℂ} {x : ℝ}
    (hf : HasDerivAt f (v x) x) (hn : 0<N f x) :
    HasDerivAt (radius f) (slope f v x) x := by
  apply ((deriv_N hf).sqrt hn.ne').congr_deriv
  unfold slope radius
  have h := Real.sqrt_pos.2 hn
  field_simp

private def accel (f v : ℝ → ℂ) (V : ℝ → ℝ) (z : ℂ) (x : ℝ) :=
  (dM f v V z x * radius f x - M f v x * slope f v x) / (radius f x)^2

private theorem accel_bound {f v : ℝ → ℂ} {V : ℝ → ℝ} {z : ℂ} {x : ℝ} (hn : 0<N f x) :
    (V x-z.re)*radius f x ≤ accel f v V z x := by
  have hp : 0 < radius f x := Real.sqrt_pos.2 hn
  have he : (radius f x)^2 = N f x := Real.sq_sqrt hn.le
  have hc := cauchy f v x
  unfold accel dM slope
  rw [le_div_iff₀ (sq_pos_of_pos hp)]
  field_simp [hp.ne']
  rw [← he] at hc ⊢
  nlinarith only [hc]

private theorem slope_deriv {f v : ℝ → ℂ} {V : ℝ → ℝ} {z : ℂ} {x : ℝ}
    (hf : HasDerivAt f (v x) x) (hv : HasDerivAt v (((V x:ℂ)-z)*f x) x)
    (hn : 0<N f x) :
    HasDerivAt (slope f v) (accel f v V z x) x :=
  (deriv_M hf hv).div (radius_deriv hf hn) (Real.sqrt_pos.2 hn).ne'

private theorem compare {f df : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (df x) x) (hpos : ∀ x ∈ Icc a b, 0 ≤ df x) :
    f a ≤ f b :=
  image_le_of_deriv_right_le_deriv_boundary (f:=fun _ => f a) (f':=fun _ => 0)
    (a:=a) (b:=b) continuousOn_const (fun _ _ => hasDerivWithinAt_const ..) le_rfl
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
    (fun x hx => hpos x ⟨hx.1,hx.2.le⟩) (right_mem_Icc.mpr hab)

theorem forbidden_amplification {f v : ℝ → ℂ} {V h dh A : ℝ → ℝ} {z : ℂ}
    {l a b r Q : ℝ} (hl : l≤a) (hab : a≤b) (hr : b+1≤r)
    (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : ∀ x, HasDerivAt v (((V x:ℂ)-z)*f x) x)
    (hn : 0<‖f l‖) (hj : 0≤(star (f l)*v l).re)
    (hfor : ∀ x ∈ Icc l r, 0≤V x-z.re)
    (hdeep : ∀ x ∈ Icc a b, h x^2≤V x-z.re)
    (hh : ∀ x ∈ Icc a b, 0≤h x ∧ -(h x)≤dh x)
    (hd : ∀ x ∈ Icc a b, HasDerivAt h (dh x) x)
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (h x) x)
    (hQ : 0≤Q) (hQb : h b≤Q) :
    h a*‖f l‖*Real.exp (A b-A a-(b-a))/(Q+1) ≤ ‖f r‖ := by
  let u := radius f
  let w := slope f v
  have hbr : b≤r := by linarith
  have hN0 : 0<N f l := by rw [N,Complex.normSq_eq_norm_sq]; positivity
  have hm (x : ℝ) (hx : x ∈ Icc l r) : 0≤M f v x := by
    apply le_trans (show 0≤M f v l from hj)
    exact compare hx.1 (fun t _ => deriv_M (hf t) (hv t))
      (fun t ht => add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (hfor t ⟨ht.1,ht.2.trans hx.2⟩)
        (Complex.normSq_nonneg _)))
  have hN (x : ℝ) (hx : x∈Icc l r) : 0<N f x := hN0.trans_le <| compare hx.1
    (fun t _ => deriv_N (hf t))
    (fun t ht => mul_nonneg (by norm_num) (hm t ⟨ht.1,ht.2.trans hx.2⟩))
  have hu (x : ℝ) (hx : x∈Icc l r) : 0<u x := Real.sqrt_pos.2 (hN x hx)
  have hw (x : ℝ) (hx : x∈Icc l r) : 0≤w x := div_nonneg (hm x hx) (hu x hx).le
  have du (x : ℝ) (hx : x∈Icc l r) : HasDerivAt u (w x) x := radius_deriv (hf x) (hN x hx)
  have dw (x : ℝ) (hx : x∈Icc l r) : HasDerivAt w (accel f v V z x) x :=
    slope_deriv (hf x) (hv x) (hN x hx)
  have monoU {x y : ℝ} (hxl : l≤x) (hxy : x≤y) (hyr : y≤r) : u x≤u y :=
    compare hxy (fun t ht => du t ⟨hxl.trans ht.1,ht.2.trans hyr⟩)
      (fun t ht => hw t ⟨hxl.trans ht.1,ht.2.trans hyr⟩)
  have monoW {x y : ℝ} (hxl : l≤x) (hxy : x≤y) (hyr : y≤r) : w x≤w y := by
    apply compare hxy (fun t ht => dw t ⟨hxl.trans ht.1,ht.2.trans hyr⟩)
    intro t ht
    have ht' : t∈Icc l r := ⟨hxl.trans ht.1,ht.2.trans hyr⟩
    exact (mul_nonneg (hfor t ht') (hu t ht').le).trans (accel_bound (hN t ht'))
  let Y := fun x => h x*u x + w x
  let T := fun x => Real.exp (x-A x)
  have ih (x : ℝ) (hx : x∈Icc a b) : x∈Icc l r := ⟨hl.trans hx.1,hx.2.trans hbr⟩
  have grow : Y a*T a ≤ Y b*T b := by
    apply compare hab (df:=fun x => (dh x*u x+h x*w x+accel f v V z x)*T x +
      Y x*((1-h x)*T x))
    · intro x hx
      have hy : HasDerivAt Y (dh x*u x+h x*w x+accel f v V z x) x :=
        ((hd x hx).mul (du x (ih x hx))).add (dw x (ih x hx))
      have ht : HasDerivAt T (T x*(1-h x)) x := ((hasDerivAt_id x).sub (hA x hx)).exp
      exact (hy.mul ht).congr_deriv (by ring)
    · intro x hx
      have hu0 := (hu x (ih x hx)).le
      have hw0 := hw x (ih x hx)
      have ha : h x^2*u x ≤ accel f v V z x := (mul_le_mul_of_nonneg_right
        (hdeep x hx) hu0).trans (accel_bound (hN x (ih x hx)))
      have hd0 := mul_le_mul_of_nonneg_right (hh x hx).2 hu0
      have hT : 0 < T x := Real.exp_pos _
      dsimp only [Y]
      exact (show 0≤(dh x*u x+h x*w x+accel f v V z x +
        (h x*u x+w x)*(1-h x))*T x by apply mul_nonneg _ hT.le; nlinarith only [ha,hd0,hw0]).trans_eq (by ring)
  have ext : u b+w b ≤ u (b+1) := by
    have h := compare (f:=fun t => u t - w b * (t-b)) (df:=fun t => w t - w b)
      (show b≤b+1 by linarith) (fun t ht => ((du t ⟨(hl.trans hab).trans ht.1,ht.2.trans hr⟩).sub
        (((hasDerivAt_id t).sub_const b).const_mul (w b))).congr_deriv (by ring))
      (fun t ht => sub_nonneg.mpr (monoW (hl.trans hab) ht.1 (ht.2.trans hr)))
    simp only [sub_self,mul_zero,sub_zero,add_sub_cancel_left,mul_one] at h
    linarith
  have hbeg : h a*u l ≤ Y a := by
    exact (mul_le_mul_of_nonneg_left (monoU le_rfl hl (hab.trans hbr))
      (hh a (left_mem_Icc.mpr hab)).1).trans (le_add_of_nonneg_right (hw a ⟨hl,hab.trans hbr⟩))
  have hend : Y b ≤ (Q+1)*u r := by
    have hub := monoU (hl.trans hab) hbr le_rfl
    have hwb := ext.trans (monoU (by linarith) hr le_rfl)
    have hUb := (hu b ⟨hl.trans hab,hbr⟩).le
    dsimp [Y]
    nlinarith only [mul_le_mul_of_nonneg_right hQb hUb,mul_le_mul_of_nonneg_left hub hQ,hwb,hUb]
  have hE : T a = Real.exp (A b-A a-(b-a))*T b := by dsimp [T]; rw [← Real.exp_add]; congr 1; ring
  have hmul : (h a*u l)*T a ≤ Y b*T b := (mul_le_mul_of_nonneg_right hbeg (Real.exp_pos _).le).trans grow
  rw [hE] at hmul
  have hg : h a*u l*Real.exp (A b-A a-(b-a))≤Y b := by
    exact (mul_le_mul_iff_right₀ (show 0<T b from Real.exp_pos _)).mp
      (show T b*(h a*u l*Real.exp (A b-A a-(b-a))) ≤ T b*Y b by
        convert hmul using 1 <;> ring)
  rw [← radius_eq f l,← radius_eq f r, div_le_iff₀ (by linarith : 0<Q+1)]
  exact hg.trans (hend.trans_eq (mul_comm ..))
/-- A complex Schrödinger solution obeys a maximum principle for its squared
modulus anywhere that the potential exceeds the real part of its energy. -/
theorem forbidden_norm_max {f v : ℝ→ℂ} {V : ℝ→ℝ} {z : ℂ} {a b t : ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x) (hv : ∀ x, HasDerivAt v (((V x:ℂ)-z)*f x) x)
    (hV : ∀ x∈Icc a b, z.re≤V x) (ht : t∈Icc a b) :
    ‖f t‖ ≤ max ‖f a‖ ‖f b‖ := by
  have h1 x := deriv_N (hf x)
  have h2 x := (deriv_M (hf x) (hv x)).const_mul 2
  have hc : ConvexOn ℝ (Icc a b) (N f) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc ..)
      (fun x _ => (h1 x).continuousAt.continuousWithinAt)
      (fun x _ => (h1 x).hasDerivWithinAt) (fun x _ => (h2 x).hasDerivWithinAt) (fun x hx =>
        mul_nonneg (by norm_num) (add_nonneg (Complex.normSq_nonneg _) (mul_nonneg
          (sub_nonneg.mpr (hV x (interior_subset hx))) (Complex.normSq_nonneg _))))
  have hab := ht.1.trans ht.2
  have h := hc.le_on_segment (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) (by rwa [segment_eq_Icc hab])
  simp only [N,Complex.normSq_eq_norm_sq] at h
  rcases le_max_iff.mp h with h|h
  · exact (le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (norm_nonneg _) h).trans (le_max_left ..)
  · exact (le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (norm_nonneg _) h).trans (le_max_right ..)

end ABCFormal.Forbidden
