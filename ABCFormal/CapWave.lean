import ABCFormal.OffsetResidue
import ABCFormal.SquareCapped
import ABCFormal.OffsetResult
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The normalized outgoing wave on the rectangle and on the entire exterior.
Its exponentially weighted overlap includes the capped input beyond the exit. -/
noncomputable section
namespace ABCFormal.CapWave
open Set Filter MeasureTheory Twilight ABCFormal.OffsetBranch ABCFormal.OffsetResidue
open scoped Topology

/-- sigma=1/q; r is the scaled barrier momentum; K=r/sigma. -/
def barrierWave (σ r k p L : ℂ) (y : ℝ) : ℂ :=
  σ*r*k*((1-Complex.I*p/(r/σ))*Complex.exp (-(r/σ*(y:ℂ)))+
       (1+Complex.I*p/(r/σ))*Complex.exp (-(r/σ*(2*L-(y:ℂ)))))

def exitWave (σ r k L : ℂ) : ℂ := 2*σ*r*k*Complex.exp (-(r/σ*L))

/-- Unnormalized cap has amplitude sin(a) at the inner edge. -/
def outsideOverlap (σ r k p : ℂ) (L a Kc : ℝ) : ℂ :=
  (∫ y : ℝ in (0)..L, barrierWave σ r k p L y *
    ((Real.sin a * Real.exp (-(Kc*y)):ℝ):ℂ)) +
  (∫ y : ℝ in Ioi 0, (exitWave σ r k L * Complex.exp (Complex.I*p*y)) *
    ((Real.sin a*Real.exp (-(Kc*L))*Real.exp (-(Kc*y)):ℝ):ℂ))

theorem barrierWave_matches {σ r k p L : ℂ} (hσ : σ≠0) (hr : r≠0) (y : ℝ) :
    barrierWave σ r k p L y = exitWave σ r k L * interfaceValue p (r/σ) (L-y) := by
  let K := r/σ
  have hK : K≠0 := div_ne_zero hr hσ
  have hp1 : Complex.exp (-(K*y)) = Complex.exp (-(K*L))*Complex.exp (K*(L-y)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hp2 : Complex.exp (-(K*(2*L-y))) = Complex.exp (-(K*L))*Complex.exp (-(K*(L-y))) := by
    rw [← Complex.exp_add]; congr 1; ring
  change σ*r*k*((1-Complex.I*p/K)*Complex.exp (-(K*y))+
        (1+Complex.I*p/K)*Complex.exp (-(K*(2*L-y)))) =
      (2*σ*r*k*Complex.exp (-(K*L)))*interfaceValue p K (L-y)
  rw [hp1,hp2,interfaceValue,sinhOverK,ite_eq_right hK,Complex.cosh,Complex.sinh]
  ring

@[simp] theorem barrierWave_exit (σ r k p : ℂ) (L : ℝ) :
    barrierWave σ r k p L L = exitWave σ r k L := by
  unfold barrierWave exitWave
  rw [show 2*(L:ℂ)-L=L by ring]
  ring

/-- Exact integral on the whole exterior, valid in the outgoing continuation
domain Im p > -Kc. -/
theorem exteriorIntegral_eq (N p : ℂ) (L a Kc : ℝ) (hdom : 0<Kc+p.im) :
    (∫ y : ℝ in Ioi 0, (N * Complex.exp (Complex.I*p*y)) *
      ((Real.sin a*Real.exp (-(Kc*L))*Real.exp (-(Kc*y)):ℝ):ℂ)) =
      N*(Real.sin a*Real.exp (-(Kc*L)):ℝ)/((Kc:ℂ)-Complex.I*p) := by
  let z := Complex.I*p-(Kc:ℂ)
  have hz : z.re<0 := by
    simp only [z, Complex.sub_re, Complex.I_mul_re, Complex.ofReal_re]
    linarith
  have H := integral_exp_mul_complex_Ioi hz 0
  have e (y : ℝ) : (N * Complex.exp (Complex.I*p*y)) *
      ((Real.sin a*Real.exp (-(Kc*L))*Real.exp (-(Kc*y)):ℝ):ℂ) =
      (N*((Real.sin a*Real.exp (-(Kc*L)):ℝ):ℂ))*Complex.exp (z*y) := by
    rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul]
    dsimp [z]; rw [sub_mul,sub_eq_add_neg,Complex.exp_add]; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul,H]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  dsimp [z]
  rw [show (Complex.I*p-Kc) = -((Kc:ℂ)-Complex.I*p) by ring,neg_div_neg_eq]
  ring

theorem barrierWave_bound {σ r k p : ℂ} {L y : ℝ} (hRe : 0 ≤ (r/σ).re) (hy : y∈Icc 0 L) :
    ‖barrierWave σ r k p L y‖ ≤ ‖σ*r*k‖*(2*(1+‖p/(r/σ)‖)) := by
  have hb (z : ℝ) (hz : 0≤z) : ‖Complex.exp (-(r/σ*(z:ℂ)))‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.neg_re,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    linarith only [mul_nonneg hRe hz]
  have h1 : ‖1-Complex.I*p/(r/σ)‖ ≤ 1+‖p/(r/σ)‖ := by
    simpa [norm_div,norm_mul] using norm_sub_le (1:ℂ) (Complex.I*p/(r/σ))
  have h2 : ‖1+Complex.I*p/(r/σ)‖ ≤ 1+‖p/(r/σ)‖ := by
    simpa [norm_div,norm_mul] using norm_add_le (1:ℂ) (Complex.I*p/(r/σ))
  have hz : (2:ℂ)*L-y=((2*L-y:ℝ):ℂ) := by push_cast; rfl
  unfold barrierWave
  rw [norm_mul,hz]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have HH := add_le_add (mul_le_mul h1 (hb _ hy.1) (norm_nonneg _) (by positivity))
    (mul_le_mul h2 (hb _ (by linarith [hy.1,hy.2] : 0≤2*L-y)) (norm_nonneg _) (by positivity))
  linarith only [HH]

def twoSines (k a : ℂ) : ℂ := ∫ x : ℝ in (0)..1, Complex.sin (k*x)*Complex.sin (a*x)
theorem twoSines_continuous : Continuous (fun t : ℂ × ℂ => twoSines t.1 t.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop
theorem twoSines_pi : twoSines Real.pi Real.pi=1/2 := by
  simpa [twoSines,firstOverlap,sineModeFunction,modeFrequency,Complex.ofReal_sin,Complex.ofReal_mul] using firstOverlap_at_pi

/-- Full cap normalization integral. Its second term is the exponential
preparation extending across both the barrier and the exterior. -/
def capNormSq (a Kc : ℝ) : ℝ :=
  (∫ x : ℝ in (0)..1, Real.sin (a*x)^2)+(∫ y : ℝ in Ioi 0, Real.sin a^2*Real.exp (-(2*Kc*y)))

theorem capNormSq_eq (a : ℝ) {Kc : ℝ} (h : 0<Kc) :
    capNormSq a Kc = (∫ x : ℝ in (0)..1, Real.sin (a*x)^2)+Real.sin a^2/(2*Kc) := by
  unfold capNormSq
  rw [integral_const_mul]
  simp_rw [show ∀ y : ℝ, -(2*Kc*y)=(-(2*Kc))*y by intro;ring]
  rw [integral_exp_mul_Ioi (by linarith : -(2*Kc)<0)]
  simp; ring

theorem outsideOverlap_bound {σ r k p : ℂ} {L a Kc : ℝ} (hL : 0≤L) (hC : 0≤Kc)
    (hRe : 0≤(r/σ).re) (hd : 1≤Kc+p.im) :
    ‖outsideOverlap σ r k p L a Kc‖ ≤
      ‖σ*r*k‖*(2*(1+‖p/(r/σ)‖))*(L+1) := by
  let W := ‖σ*r*k‖*(2*(1+‖p/(r/σ)‖))
  have hW : 0≤W := by dsimp [W]; positivity
  have hpsi (y : ℝ) (hy : 0≤y) : ‖((Real.sin a*Real.exp (-(Kc*y)):ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hC hy)))
  have h1 : ‖∫ y : ℝ in (0)..L,barrierWave σ r k p L y *
      ((Real.sin a*Real.exp (-(Kc*y)):ℝ):ℂ)‖ ≤ W*L := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=W) ?_).trans_eq
    · simp [abs_of_nonneg hL]
    · intro y hy
      have hmem : y ∈ Icc (0:ℝ) L := Ioc_subset_Icc_self (by simpa only [uIoc_of_le hL] using hy)
      rw [norm_mul]
      exact (mul_le_mul (barrierWave_bound hRe hmem) (hpsi _ hmem.1) (norm_nonneg _) hW).trans_eq (mul_one ..)
  have hn : ‖exitWave σ r k L‖≤W := by
    rw [← barrierWave_exit σ r k p L]
    exact barrierWave_bound hRe ⟨hL,le_rfl⟩
  have hden : 1 ≤ ‖(Kc:ℂ)-Complex.I*p‖ := by
    apply hd.trans
    simpa only [Complex.sub_re,Complex.ofReal_re,Complex.I_mul_re,sub_neg_eq_add] using
      Complex.re_le_norm ((Kc:ℂ)-Complex.I*p)
  unfold outsideOverlap
  rw [exteriorIntegral_eq _ _ _ _ _ (by linarith)]
  apply (norm_add_le ..).trans
  rw [norm_div,norm_mul]
  have h2 : ‖exitWave σ r k L‖ * ‖((Real.sin a*Real.exp (-(Kc*L)):ℝ):ℂ)‖ /
      ‖(Kc:ℂ)-Complex.I*p‖ ≤ W := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hden)).mpr
    exact (mul_le_mul hn (hpsi _ hL) (norm_nonneg _) hW).trans
      (mul_le_mul_of_nonneg_left hden hW)
  exact (add_le_add h1 h2).trans_eq (by change W*L+W=W*(L+1); ring)

end ABCFormal.CapWave
