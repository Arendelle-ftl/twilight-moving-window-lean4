import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The point-kernel jump from two Cauchy columns at one fixed energy.
Only the unit Wronskian and the reality of the regular column at the
exit are required. This algebra also applies to absolutely continuous
transfer matrices. -/
noncomputable section
namespace ABCFormal.PaperGreenAlgebra
open Complex
open scoped ComplexConjugate

def F (s ds p : ℂ) := ds - I*p*s
def H (n dn p : ℂ) := I*p*n - dn

/-- Exit-normalized Jost solution divided by its value at the wall. -/
def ordered (n s : ℝ → ℂ) (dn ds : ℂ) (b : ℝ) (p : ℂ) (x y : ℝ) :=
  s (min x y) * (F (s b) ds p * n (max x y) + H (n b) dn p * s (max x y)) / F (s b) ds p

theorem flux {n s dn ds : ℂ} (hdet : n*ds-dn*s=1) (p : ℂ) :
    H n dn p * F s ds (-p) - H n dn (-p) * F s ds p = 2*I*p := by
  unfold H F
  linear_combination (2*I*p)*hdet

theorem pair_nonzero {n s dn ds : ℂ} (hdet : n*ds-dn*s=1)
    (hs : conj s = s) (hd : conj ds = ds) {t : ℝ} (ht : t ≠ 0) :
    F s ds (t:ℂ) ≠ 0 ∧ F s ds (-(t:ℂ)) ≠ 0 := by
  have flip : F s ds (-(t:ℂ)) = conj (F s ds (t:ℂ)) := by
    simp only [F,map_sub,map_mul,conj_I,conj_ofReal,hs,hd]
    ring
  have hf := flux hdet (t:ℂ)
  have hn : F s ds (t:ℂ) ≠ 0 := by
    intro hz
    simp only [flip,hz,map_zero,mul_zero,sub_zero] at hf
    exact (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ofReal_ne_zero.mpr ht)) hf.symm
  exact ⟨hn, by rw [flip]; exact (map_ne_zero (starRingEnd ℂ)).mpr hn⟩

theorem jump (n s : ℝ → ℂ) (dn ds : ℂ) (b : ℝ)
    (hdet : n b*ds-dn*s b=1) (hs : conj (s b)=s b) (hd : conj ds=ds)
    {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    (ordered n s dn ds b (t:ℂ) x y-ordered n s dn ds b (-(t:ℂ)) x y)/(2*(Real.pi:ℂ)*I) =
      (t:ℂ)*s x*s y / ((Real.pi:ℂ)*F (s b) ds (t:ℂ)*F (s b) ds (-(t:ℂ))) := by
  obtain ⟨hp,hm⟩ := pair_nonzero hdet hs hd ht
  have sorted : s (min x y)*s (max x y) = s x*s y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,mul_comm]
  have diff : ordered n s dn ds b (t:ℂ) x y - ordered n s dn ds b (-(t:ℂ)) x y =
      s (min x y)*s (max x y) * ((H (n b) dn (t:ℂ)*F (s b) ds (-(t:ℂ)) -
        H (n b) dn (-(t:ℂ))*F (s b) ds (t:ℂ))/(F (s b) ds (t:ℂ)*F (s b) ds (-(t:ℂ)))) := by
    simp only [ordered]
    field_simp [hp,hm]
    ring
  rw [diff,flux hdet,sorted]
  field_simp [hp,hm,I_ne_zero,ofReal_ne_zero.mpr Real.pi_ne_zero]

end ABCFormal.PaperGreenAlgebra
