import ABCFormal.ProfileTransfer
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Picone's identity for the actual one-sided differential equations of a
finite-jump barrier and of its cap. Cauchy data are matched at the jumps.
The Rayleigh comparison uses the interior Dirichlet form core. -/
noncomputable section
namespace ABCFormal.ProfileCap
open Set Filter MeasureTheory
open scoped Interval Topology

private theorem picone_derivative_eq (V E u du f df : ℝ) (hn : u ≠ 0) :
    (((V - E) * u * u - du * du) / u ^ 2) * f ^ 2 +
      (du / u) * (2 * f * df) =
      (df ^ 2 + V * f ^ 2 - E * f ^ 2) - (df - du / u * f) ^ 2 := by
  field_simp [hn]; ring

set_option maxHeartbeats 1000000 in
/-- Local variational inequality on a compact subinterval where the cap wave
is positive. The potential needs only local integrability. -/
theorem right_rayleigh {V u du f df : ℝ→ℝ} {a b E : ℝ} (hab : a≤b)
    (hV : IntervalIntegrable V volume a b)
    (cu : ContinuousOn u (Icc a b)) (cv : ContinuousOn du (Icc a b))
    (hpos : ∀ x∈Icc a b, 0<u x)
    (hu : ∀ x∈Ioo a b, HasDerivWithinAt u (du x) (Ioi x) x)
    (hv : ∀ x∈Ioo a b, HasDerivWithinAt du ((V x-E)*u x) (Ioi x) x)
    (hf : ∀ x∈Icc a b, HasDerivAt f (df x) x)
    (hdf : ContinuousOn df (Icc a b)) (ha : f a=0) (hb : f b=0) :
    E*(∫ x in a..b, f x^2) ≤ ∫ x in a..b, df x^2+V x*f x^2 := by
  let P := fun x => du x/u x*f x^2
  let Q := fun x => df x^2+V x*f x^2-E*f x^2
  let S := fun x => (df x-du x/u x*f x)^2
  have cf : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have iK := (hdf.pow 2).intervalIntegrable_of_Icc (μ:=volume) hab
  have iVf := hV.mul_continuousOn (by simpa [uIcc_of_le hab] using cf.pow 2)
  have iF := (cf.pow 2).intervalIntegrable_of_Icc (μ:=volume) hab
  have iEF := iF.const_mul E
  have iQ : IntervalIntegrable Q volume a b := (iK.add iVf).sub iEF
  have cS : ContinuousOn S (Icc a b) :=
    (hdf.sub ((cv.div cu (fun x hx => (hpos x hx).ne')).mul cf)).pow 2
  have iS := cS.intervalIntegrable_of_Icc (μ:=volume) hab
  have hP : ContinuousOn P (Icc a b) := (cv.div cu (fun x hx => (hpos x hx).ne')).mul (cf.pow 2)
  have hp (x : ℝ) (hx : x∈Ioo a b) : HasDerivWithinAt P (Q x-S x) (Ioi x) x := by
    have hxi := Ioo_subset_Icc_self hx
    apply (((hv x hx).fun_div (hu x hx) (hpos x hxi).ne').fun_mul
      (((hf x hxi).hasDerivWithinAt (s:=Ioi x)).fun_pow 2)).congr_deriv
    simpa only [Q, S, Nat.reduceSub, pow_one, Nat.cast_ofNat] using
      picone_derivative_eq (V x) E (u x) (du x) (f x) (df x) (hpos x hxi).ne'
  have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hP hp (iQ.sub iS)
  rw [intervalIntegral.integral_sub iQ iS] at H
  have HS : 0≤∫ x in a..b, Q x := by
    have eqn : (∫ x in a..b, Q x)=(∫ x in a..b, S x) := by simpa [P,ha,hb,sub_eq_zero] using H
    exact eqn ▸ intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have split : (∫ x in a..b, Q x) =
      (∫ x in a..b, df x ^ 2 + V x * f x ^ 2) - E * ∫ x in a..b, f x ^ 2 := by
    calc
      _ = (∫ x in a..b, df x ^ 2 + V x * f x ^ 2) - ∫ x in a..b, E * f x ^ 2 :=
        intervalIntegral.integral_sub (f := fun x => df x ^ 2 + V x * f x ^ 2)
          (g := fun x => E * f x ^ 2) (iK.add iVf) iEF
      _ = _ := by rw [intervalIntegral.integral_const_mul E (fun x => f x ^ 2)]
  exact sub_nonneg.mp (split ▸ HS)

/-- Positive finite-profile cap modes minimize the Rayleigh quotient in the
sense of a lower bound for all C¹ compactly supported interior tests. -/
theorem finite_profile_rayleigh_core {V u du f : ℝ→ℝ} {E : ℝ}
    (hV : ProfileTransfer.FiniteProfile V)
    (cu : ContinuousOn u (Ioi 0)) (cv : ContinuousOn du (Ioi 0))
    (hpos : ∀ x>0, 0<u x)
    (hu : ∀ x>0, HasDerivWithinAt u (du x) (Ioi x) x)
    (hv : ∀ x>0, HasDerivWithinAt du ((V x-E)*u x) (Ioi x) x)
    (hC : ContDiff ℝ 1 f) (hcompact : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    E*(∫ x in Ioi (0:ℝ), f x^2) ≤ ∫ x in Ioi (0:ℝ), (deriv f x)^2+V x*f x^2 := by
  have H : ∃ a b : ℝ, 0<a ∧ a<b ∧ tsupport f ⊆ Ioo a b := by
    rcases (tsupport f).eq_empty_or_nonempty with hz|hn
    · exact ⟨1,2,by norm_num,by norm_num,by simp [hz]⟩
    obtain ⟨l,hl,hmin⟩ := hcompact.exists_isMinOn hn (continuousOn_id (s:=tsupport f))
    obtain ⟨r,hr,hmax⟩ := hcompact.exists_isMaxOn hn (continuousOn_id (s:=tsupport f))
    have hpos' : 0<l := hs hl
    have hlr : l≤r := hmin hr
    refine ⟨l/2,r+1,half_pos hpos',by linarith,?_⟩
    intro x hx
    have h1 : l≤x := hmin hx
    have h2 : x≤r := hmax hx
    exact ⟨by linarith,by linarith⟩
  obtain ⟨a,b,ha,hab,hin⟩ := H
  let Q := fun x => (deriv f x)^2+V x*f x^2
  have hzero {x : ℝ} (hx : x∉Ioo a b) : f x=0 ∧ deriv f x=0 :=
    ⟨Function.notMem_support.mp (mt (fun h => hin (subset_tsupport _ h)) hx),
      Function.notMem_support.mp (mt (fun h => hin (support_deriv_subset h)) hx)⟩
  have transfer (φ : ℝ→ℝ) (hφ : Function.support φ ⊆ Ioc a b) :
      (∫ x in a..b,φ x) = ∫ x in Ioi (0:ℝ),φ x := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset hφ]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun x hx => Function.notMem_support.mp (mt (fun hy => ha.trans (hφ hy).1) hx)
  have hm : Function.support (fun x => f x^2) ⊆ Ioc a b := by
    intro x hx
    apply Ioo_subset_Ioc_self
    by_contra H
    exact hx (by simp [(hzero H).1])
  have hQ : Function.support Q ⊆ Ioc a b := by
    intro x hx
    apply Ioo_subset_Ioc_self
    by_contra H
    exact hx (by simp [Q,(hzero H).1,(hzero H).2])
  rw [← transfer _ hm]
  change _ ≤ ∫ x in Ioi (0:ℝ), Q x
  rw [← transfer _ hQ]
  have hI : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  exact right_rayleigh hab.le (hV.intervalIntegrable a b) (cu.mono hI) (cv.mono hI)
    (fun x hx => hpos x (hI hx)) (fun x hx => hu x (ha.trans hx.1))
    (fun x hx => hv x (ha.trans hx.1)) (fun x _ => (hC.differentiable (by norm_num) x).hasDerivAt)
    (hC.continuous_deriv (by norm_num)).continuousOn (hzero (by simp)).1 (hzero (by simp)).1

end ABCFormal.ProfileCap
