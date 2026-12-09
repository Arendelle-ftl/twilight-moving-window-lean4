import ABCFormal.SquareFourier
import Twilight.StripBounds

/-! Fixed-parameter high-energy control in the entire horizontal unit strip.
The transfer invariant gives the determinant as one plus two small terms. -/
noncomputable section
namespace ABCFormal.Square
open Twilight Filter
open scoped Topology

theorem delta_invariant (s β L : ℝ) (z : ℂ) :
    delta s β L z = 1 + ((s:ℂ)^2-(β:ℂ)^2)*well s 1 z ^ 2 +
      (β:ℂ)^2*U s β L z ^ 2 := by
  have hw : wellD s 1 z ^ 2 - ((s:ℂ)^2-z)*well s 1 z ^ 2 = 1 :=
    energyBarrier_determinant _ _
  have hb : wellD β L z ^ 2 - ((β:ℂ)^2-z)*well β L z ^ 2 = 1 :=
    energyBarrier_determinant _ _
  unfold delta U V
  linear_combination hw + ((wellD s 1 z)^2-((β:ℂ)^2-z)*(well s 1 z)^2)*hb

theorem well_high {s x t : ℝ} {z : ℂ} (ht : 1 ≤ t) (hx : t^2=z.re)
    (hs : 2*s^2 ≤ z.re) (hi : |z.im| ≤ 1) :
    ‖wellD s x z‖ ≤ Real.exp |x| ∧ ‖well s x z‖ ≤ 2*Real.exp |x| /t := by
  let w : ℂ := (s:ℂ)^2-z
  let K := energySqrt w
  have hK : K^2=w := energySqrt_sq w
  have hwr : w.re = s^2-z.re := by simp [w,← Complex.ofReal_pow]
  have hwi : |w.im| ≤ 1 := by simpa [w,← Complex.ofReal_pow] using hi
  have hre : w.re ≤ 0 := by rw [hwr]; linarith [sq_nonneg s]
  have hKr := squareRoot_re_bound hK hre hwi
  have hnorm : ‖K‖^2=‖w‖ := by rw [← norm_pow,hK]
  have hlow : t/2 ≤ ‖K‖ := by
    have hnormre := Complex.abs_re_le_norm w
    rw [abs_of_nonpos hre,hwr] at hnormre
    apply (sq_le_sq₀ (by linarith : 0 ≤ t/2) (norm_nonneg K)).mp
    nlinarith [sq_nonneg t]
  have hKn : K ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖K‖ ≠ 0)
  have hxr : |(K*(x:ℂ)).re| ≤ |x| := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,abs_mul]
    simpa using mul_le_mul_of_nonneg_right hKr (abs_nonneg x)
  change ‖Complex.cosh (K*(x:ℂ))‖ ≤ _ ∧ ‖sinhOverK K (x:ℂ)‖ ≤ _
  constructor
  · exact (norm_cosh_le_exp_abs_re _).trans (Real.exp_le_exp.mpr hxr)
  · rw [sinhOverK,ite_eq_right hKn,norm_div]
    have hv := (norm_sinh_le_exp_abs_re _).trans (Real.exp_le_exp.mpr hxr)
    rw [div_le_div_iff₀ (norm_pos_iff.mpr hKn) (by linarith : 0<t)]
    calc
      _ ≤ Real.exp |x| *t := mul_le_mul_of_nonneg_right hv (by linarith)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlow (Real.exp_pos |x|).le]

theorem U_high {s β L t : ℝ} {z : ℂ} (ht : 1≤t) (hx : t^2=z.re)
    (hs : 2*s^2 ≤ z.re) (hb : 2*β^2 ≤ z.re) (hi : |z.im| ≤ 1) :
    ‖U s β L z‖ ≤ 4*Real.exp |L| *Real.exp 1/t := by
  obtain ⟨hc,hu⟩ := well_high (s:=s) (x:=1) ht hx hs hi
  rw [abs_one] at hc hu
  obtain ⟨hd,hv⟩ := well_high (s:=β) (x:=L) ht hx hb hi
  calc
    _ ≤ ‖wellD β L z * well s 1 z‖ + ‖well β L z * wellD s 1 z‖ := norm_add_le .. 
    _ ≤ Real.exp |L| *(2*Real.exp 1/t)+(2*Real.exp |L| /t)*Real.exp 1 := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul hd hu (norm_nonneg _) (Real.exp_pos _).le)
        (mul_le_mul hv hc (norm_nonneg _) (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- Explicit strip norm control, sufficient to dominate the complete high-energy
density by an integrable inverse square. -/
theorem high_strip_two_sided (s β L : ℝ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ ∀ z : ℂ, R≤z.re → |z.im|≤1 →
      1/2 ≤ ‖delta s β L z‖ ∧ ‖delta s β L z‖ ≤ 3/2 ∧
      ‖energySqrt z * (2*survivalFactor s β L z)‖ ≤ C / z.re^2 := by
  let A := 2 * Real.exp 1
  let B := 4 * Real.exp |L| * Real.exp 1
  let M := |s^2-β^2| *A^2 + β^2*B^2
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hM : 0≤M := by dsimp [M]; positivity
  let R := 1+2*s^2+2*β^2+2*M+2*(Real.pi^2+s^2)
  have hR : 1≤R := by dsimp [R]; linarith [sq_nonneg s,sq_nonneg β,sq_nonneg Real.pi]
  let J := 2*Real.pi*A
  use R, 8*J^2/Real.pi, hR
  refine ⟨by dsimp [J,A]; positivity, ?_⟩
  intro z hzr hi
  let t := Real.sqrt z.re
  have htx : t^2=z.re := Real.sq_sqrt (by linarith : 0≤z.re)
  have ht : 1≤t := by nlinarith [Real.sqrt_nonneg z.re]
  have hs : 2*s^2 ≤ z.re := by dsimp [R] at hzr; linarith only [hM,hzr,sq_nonneg β,sq_nonneg Real.pi,sq_nonneg s]
  have hb : 2*β^2 ≤ z.re := by dsimp [R] at hzr; linarith [sq_nonneg s,sq_nonneg Real.pi]
  have hM' : 2*M ≤ z.re := by dsimp [R] at hzr; linarith [sq_nonneg s,sq_nonneg β,sq_nonneg Real.pi]
  have hpi : 2*(Real.pi^2+s^2) ≤ z.re := by dsimp [R] at hzr; linarith [sq_nonneg s,sq_nonneg β]
  have ht' : 0<t := by linarith
  have hzp : 0<z.re := by linarith
  have hw : ‖well s 1 z‖ ≤ A/t := by simpa only [A,abs_one] using (well_high (x:=1) ht htx hs hi).2
  have hU : ‖U s β L z‖ ≤ B/t := U_high ht htx hs hb hi
  have hdel : ‖delta s β L z - 1‖ ≤ M/z.re := by
    rw [delta_invariant,show ∀ a b : ℂ,1+a+b-1=a+b by intros; ring]
    calc
      _ ≤ ‖((s:ℂ)^2-(β:ℂ)^2)*well s 1 z^2‖ + ‖(β:ℂ)^2*U s β L z^2‖ := norm_add_le ..
      _ ≤ |s^2-β^2| *(A/t)^2 + β^2*(B/t)^2 := by
        simp only [norm_mul,norm_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs,sq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hU 2) (sq_nonneg _))
      _ = _ := by rw [← htx]; dsimp [M]; ring
  have hhalf : ‖delta s β L z-1‖ ≤ 1/2 := by
    apply hdel.trans ((div_le_iff₀ hzp).mpr ?_)
    calc
      M = (1/2:ℝ)*(2*M) := by ring
      _ ≤ (1/2:ℝ)*z.re := mul_le_mul_of_nonneg_left hM' (by norm_num)
  have hlow : 1/2 ≤ ‖delta s β L z‖ := by
    have h := norm_sub_norm_le (1:ℂ) (delta s β L z)
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hupp : ‖delta s β L z‖ ≤ 3/2 := by
    have h := norm_sub_norm_le (delta s β L z) (1:ℂ)
    rw [norm_one] at h
    linarith
  refine ⟨hlow,hupp,?_⟩
  let Q : ℂ := (Real.pi:ℂ)^2+((s:ℂ)^2-z)
  have hQr : Q.re=Real.pi^2+s^2-z.re := by simp [Q,← Complex.ofReal_pow]; ring
  have hQ : z.re/2 ≤ ‖Q‖ := by
    have h := Complex.abs_re_le_norm Q
    rw [hQr,abs_of_nonpos (by linarith)] at h
    linarith
  have hQp : 0<‖Q‖ := by linarith
  have hOverlap : ‖modeOverlap s z‖ ≤ J/(t*z.re) := by
    rw [modeOverlap_eq (norm_pos_iff.mp hQp),norm_div,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    apply (div_le_div_iff₀ hQp (mul_pos ht' hzp)).mpr
    have h1 := (le_div_iff₀ ht').mp hw
    calc
      _ ≤ (Real.pi*A)*z.re := by nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤Real.pi*z.re by positivity)]
      _ ≤ _ := by dsimp [J]; nlinarith [mul_le_mul_of_nonneg_left hQ (show 0≤2*Real.pi*A by positivity)]
  have hroot : ‖energySqrt z‖ ≤ 2*t := by
    have hsq : ‖energySqrt z‖^2=‖z‖ := by rw [← norm_pow,energySqrt_sq]
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hzp] at h
    nlinarith [norm_nonneg (energySqrt z),mul_self_nonneg (‖energySqrt z‖-2*t)]
  unfold survivalFactor
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hdelp : 0 < ‖delta s β L z‖ := by linarith
  have hfrac : ‖modeOverlap s z‖^2/(Real.pi*‖delta s β L z‖) ≤
      (J/(t*z.re))^2/(Real.pi*(1/2)) :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hOverlap 2)
      (by positivity) (mul_le_mul_of_nonneg_left hlow Real.pi_pos.le)
  calc
    _ ≤ (2*t)*(2*((J/(t*z.re))^2/(Real.pi*(1/2)))) :=
      mul_le_mul hroot (mul_le_mul_of_nonneg_left hfrac (by norm_num)) (by positivity) (by positivity)
    _ = (8*J^2/Real.pi/z.re^2)/t := by
      field_simp [ht'.ne',hzp.ne',Real.pi_ne_zero]
      ring
    _ ≤ _ := div_le_self (by positivity) ht

theorem high_strip_control (s β L : ℝ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ ∀ z : ℂ, R≤z.re → |z.im|≤1 →
      1/2 ≤ ‖delta s β L z‖ ∧
      ‖energySqrt z * (2*survivalFactor s β L z)‖ ≤ C / z.re^2 := by
  obtain ⟨R,C,hR,hC,h⟩ := high_strip_two_sided s β L
  exact ⟨R,C,hR,hC,fun z hz hi => ⟨(h z hz hi).1,(h z hz hi).2.2⟩⟩

end ABCFormal.Square
