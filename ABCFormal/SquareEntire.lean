import ABCFormal.SquareFourier
import Twilight.SineHilbert

/-! The apparent pole of the boxed-ground overlap at w=s²+π² is removable.
We prove this for the actual spatial integral, including its value at the mode. -/
noncomputable section
namespace ABCFormal.Square
open Twilight Filter
open scoped Topology

theorem well_eq_sin {s : ℝ} {w k : ℂ} (hk : k^2=w-(s:ℂ)^2) (hn : k≠0)
    (y : ℝ) : well s y w = Complex.sin (k*y)/k := by
  have hK : (k*Complex.I)^2=(s:ℂ)^2-w := by rw [mul_pow,Complex.I_sq,hk]; ring
  rw [well,energyBarrierSine_eq _ hK,sinhOverK,ite_eq_right (mul_ne_zero hn Complex.I_ne_zero),
    show (k*Complex.I)*y=(k*y)*Complex.I by ring,Complex.sinh_mul_I]
  field_simp

private theorem overlap_first_mode (s : ℝ) :
    modeOverlap s ((s:ℂ)^2+(Real.pi:ℂ)^2) = (1/2:ℂ)/Real.pi := by
  let a : ℂ := Real.pi
  have ha : a≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk : a^2=((s:ℂ)^2+a^2)-(s:ℂ)^2 := by ring
  unfold modeOverlap
  change (∫ y : ℝ in (0)..1, well s y ((s:ℂ)^2+a^2)*(Real.sin (Real.pi*y):ℂ))=_
  simp_rw [well_eq_sin hk ha]
  have he (y : ℝ) : Complex.sin (a * y) / a * (Real.sin (Real.pi * y):ℂ) =
      (sineModeFunction 0 y*sineModeFunction 0 y)/a := by
    simp [sineModeFunction,a,← Complex.ofReal_mul,← Complex.ofReal_sin]
    push_cast
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_div,integral_sineMode_mul]
  simp [a]

theorem modeOverlap_analytic_all (s : ℝ) (z : ℂ) : AnalyticAt ℂ (modeOverlap s) z := by
  let a : ℂ := Real.pi
  have ha : a≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hz : a^2+((s:ℂ)^2-z)=0
  · have hz' : z=(s:ℂ)^2+a^2 := by linear_combination -hz
    subst z
    let z₀ : ℂ := (s:ℂ)^2+a^2
    let k := fun w : ℂ => energySqrt (w-(s:ℂ)^2)
    have hk0 : k z₀=a := by
      dsimp [k,z₀]
      rw [add_sub_cancel_left,energySqrt,one_div,Complex.sq_cpow_two_inv (by exact Real.pi_pos : 0<a.re)]
    have hak : AnalyticAt ℂ k z₀ := by
      apply (analyticAt_id.sub analyticAt_const).cpow analyticAt_const
      left
      simp [z₀,a,← Complex.ofReal_pow, Real.pi_pos]
    have hik : k z₀*(k z₀+a)≠0 := by rw [hk0]; exact mul_ne_zero ha (by simpa [← two_mul] using mul_ne_zero (by norm_num : (2:ℂ)≠0) ha)
    have hn := (hak.continuousAt.mul (hak.continuousAt.add continuousAt_const)).eventually_ne hik
    have cane : AnalyticAt ℂ (fun z => a*sineQuotient (k z-a)/(k z*(k z+a))) z₀ :=
      ((analyticAt_const.mul ((analyticAt_sineQuotient _).comp (hak.sub analyticAt_const))).div
        (hak.mul (hak.add analyticAt_const)) hik)
    apply cane.congr
    filter_upwards [hn] with w hw
    have hk2 : (k w)^2=w-(s:ℂ)^2 := energySqrt_sq _
    have h1 : k w ≠ 0 := (mul_ne_zero_iff.mp hw).1
    have h2 : k w+a ≠ 0 := (mul_ne_zero_iff.mp hw).2
    by_cases he : k w=a
    · have heq : w=(s:ℂ)^2+a^2 := by rw [he] at hk2; linear_combination -hk2
      rw [show modeOverlap s w=(1/2:ℂ)/Real.pi by rw [heq]; exact overlap_first_mode s,he,sub_self]
      change a*sineQuotient 0/(a*(a+a))=(1/2:ℂ)/a
      simp [sineQuotient]; field_simp [ha]; ring
    · have hne : a^2+((s:ℂ)^2-w)≠0 := by
        intro hh
        have haa : (k w)^2=a^2 := by linear_combination hk2-hh
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp haa with h|h
        · exact he h
        · exact h2 (by rw [h]; ring)
      rw [modeOverlap_eq hne,well_eq_sin hk2 h1,sineQuotient,ite_eq_right (sub_ne_zero.mpr he)]
      have hsin : Complex.sin (k w-a) = -Complex.sin (k w) := by simp [Complex.sin_sub,a]
      rw [hsin]
      simp only [Complex.ofReal_one,mul_one]
      change _ = a * (Complex.sin (k w) / k w) / (a^2+((s:ℂ)^2-w))
      field_simp [h1,h2,hne,sub_ne_zero.mpr he]
      linear_combination -(Complex.sin (k w))*hk2
  · have hc : ContinuousAt (fun w : ℂ => a^2+((s:ℂ)^2-w)) z := by fun_prop
    apply AnalyticAt.congr
      ((analyticAt_const.mul (well_analytic s 1 z)).div
        (analyticAt_const.add (analyticAt_const.sub analyticAt_id)) hz)
    filter_upwards [hc.eventually_ne hz] with w hw
    exact (modeOverlap_eq hw).symm

end ABCFormal.Square
