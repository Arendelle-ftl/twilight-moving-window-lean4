import ABCFormal.PaperMeasurableTransfer

/-! The exit-normalized Jost wave for a compactly supported measurable
potential, including its wall value and its exterior plane-wave condition. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Complex MeasureTheory Set Filter
open scoped Topology Interval ComplexConjugate

def State.combine {Q : ℝ → ℝ} {z : ℂ} (n s : State Q z) (A B : ℂ) : State Q z where
  y x := A*n.y x+B*s.y x
  r x := A*n.r x+B*s.r x
  dy x := (((n.dy x).const_mul A).add ((s.dy x).const_mul B)).congr_deriv (by ring)
  dr x := (((n.dr x).const_mul A).add ((s.dr x).const_mul B)).congr_deriv (by ring)

def jost {Q : ℝ → ℝ} (hc : Continuous Q) (p : ℂ) (b : ℝ) : State Q (p^2) :=
  let n := column hc (p^2) (1,0)
  let s := column hc (p^2) (0,1)
  n.combine s (PaperGreenAlgebra.F (s.y b) (s.slope b) p)
    (PaperGreenAlgebra.H (n.y b) (n.slope b) p)

theorem jost_data {Q : ℝ → ℝ} (hc : Continuous Q) (p : ℂ) (b : ℝ) :
    let f := jost hc p b
    let s := column hc (p^2) (0,1)
    f.y b=1 ∧ f.slope b=I*p ∧ f.y 0=PaperGreenAlgebra.F (s.y b) (s.slope b) p := by
  let n := column hc (p^2) (1,0)
  let s := column hc (p^2) (0,1)
  have H := column_det hc (p^2) b
  change n.y b*s.slope b-n.slope b*s.y b=1 at H
  have hn := (column_initial hc (p^2) (1,0)).1
  have hs := (column_initial hc (p^2) (0,1)).1
  change n.y 0=1 at hn
  change s.y 0=0 at hs
  let A := PaperGreenAlgebra.F (s.y b) (s.slope b) p
  let B := PaperGreenAlgebra.H (n.y b) (n.slope b) p
  change A*n.y b+B*s.y b=1 ∧ (Q b:ℂ)*(A*n.y b+B*s.y b)+(A*n.r b+B*s.r b)=I*p ∧
    A*n.y 0+B*s.y 0=A
  refine ⟨?_,?_,by rw [hn,hs]; ring⟩
  · dsimp only [A,B,PaperGreenAlgebra.F,PaperGreenAlgebra.H]
    linear_combination H
  · dsimp only [A,B,PaperGreenAlgebra.F,PaperGreenAlgebra.H,State.slope] at *
    linear_combination I*p*H

theorem jost_wronskian {Q : ℝ → ℝ} (hc : Continuous Q) (p : ℂ) (b x : ℝ) :
    let f := jost hc p b
    let s := column hc (p^2) (0,1)
    f.y x*s.slope x-f.slope x*s.y x=f.y 0 := by
  let f := jost hc p b
  let s := column hc (p^2) (0,1)
  have W := f.wronskian s x
  obtain ⟨hs,hr⟩ := column_initial hc (p^2) (0,1)
  change s.y 0=0 at hs
  change s.r 0=1 at hr
  rw [hs,hr,mul_zero,mul_one,sub_zero] at W
  change f.y x*s.slope x-f.slope x*s.y x=f.y 0
  unfold State.slope
  linear_combination W

theorem primitive_outside {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    {b : ℝ} (ext : ∀ x, b<x → V x=0) {x : ℝ} (hx : b≤x) :
    primitive V x=primitive V b := by
  have integr (u v : ℝ) : IntervalIntegrable V volume u v := by
    rw [intervalIntegrable_iff]
    exact (hV.integrableOn_isCompact isCompact_uIcc).mono_set Ioc_subset_Icc_self
  have hz : (∫ t in b..x, V t)=0 := by
    rw [intervalIntegral.integral_of_le hx]
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun t ht => ext t ht.1
  have eq := intervalIntegral.integral_add_adjacent_intervals (integr 0 b) (integr b x)
  simpa [primitive,hz] using eq.symm

private def plane (a : ℂ) (x : ℝ) := Complex.exp (a*(x:ℂ))

private theorem plane_d (a : ℂ) (x : ℝ) : HasDerivAt (plane a) (a*plane a x) x := by
  have h := ((hasDerivAt_id (x:ℂ)).const_mul a).cexp
  simpa [plane, mul_comm] using! h.comp_ofReal

/-- On the whole free exterior the wave obtained by back-propagating the
Jost boundary values is the outgoing exponential for every complex p. -/
theorem jost_exterior {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    {b : ℝ} (ext : ∀ t, b<t → V t=0) (p : ℂ) {x : ℝ} (hx : b≤x) :
    (jost (continuous_primitive hV) p b).y x=Complex.exp (I*p*((x-b:ℝ):ℂ)) := by
  let Q := primitive V
  let f := jost (continuous_primitive hV) p b
  let a := I*p
  let w := fun y : ℝ => (Q b:ℂ)*f.y y+f.r y-a*f.y y
  have ip : a^2= -p^2 := by dsimp [a]; rw [mul_pow,I_sq]; ring
  have hq (t : ℝ) (ht : b≤t) : Q t=Q b := primitive_outside hV ext ht
  have H := jost_data (continuous_primitive hV) p b
  change f.y b=1 ∧ f.slope b=a ∧ _ at H
  have w0 : w b=0 := by
    change f.slope b-a*f.y b=0
    rw [H.1,H.2.1,mul_one,sub_self]
  have cf : Continuous f.y := continuous_iff_continuousAt.mpr fun t => (f.dy t).continuousAt
  have cr : Continuous f.r := continuous_iff_continuousAt.mpr fun t => (f.dr t).continuousAt
  have cw : Continuous w := ((continuous_const.mul cf).add cr).sub (continuous_const.mul cf)
  have dW (t : ℝ) (ht : b≤t) : HasDerivAt w (-a*w t) t := by
    have d := ((((f.dy t).const_mul (Q b:ℂ)).add (f.dr t)).sub ((f.dy t).const_mul a))
    change HasDerivAt w _ t at d
    apply d.congr_deriv
    change (Q b:ℂ)*((Q t:ℂ)*f.y t+f.r t)+(-((Q t:ℂ)^2+p^2)*f.y t-(Q t:ℂ)*f.r t)-
      a*((Q t:ℂ)*f.y t+f.r t)= -a*((Q b:ℂ)*f.y t+f.r t-a*f.y t)
    rw [hq t ht]
    linear_combination -(f.y t)*ip
  have zero (y : ℝ) (hy : y∈Icc b x) : w y=0 := by
    have cpl : Continuous (plane a) := continuous_iff_continuousAt.mpr fun t => (plane_d a t).continuousAt
    have E := constant_of_has_deriv_right_zero (cpl.mul cw).continuousOn
      (fun t ht => (((plane_d a t).mul (dW t ht.1)).hasDerivWithinAt.congr_deriv (by ring))) y hy
    simp only [Pi.mul_apply] at E
    rw [w0,mul_zero,mul_eq_zero] at E
    exact E.resolve_left (Complex.exp_ne_zero _)
  have cpl : Continuous (plane (-a)) :=
    continuous_iff_continuousAt.mpr fun t => (plane_d (-a) t).continuousAt
  have C := constant_of_has_deriv_right_zero (cpl.mul cf).continuousOn
    (fun t ht => by
      have d := (plane_d (-a) t).mul (f.dy t)
      apply d.hasDerivWithinAt.congr_deriv
      have h := zero t (Ico_subset_Icc_self ht)
      dsimp only [w] at h
      change -a*plane (-a) t*f.y t+plane (-a) t*((Q t:ℂ)*f.y t+f.r t)=0
      rw [hq t ht.1]
      linear_combination plane (-a) t*h) x (right_mem_Icc.mpr hx)
  simp only [Pi.mul_apply] at C
  rw [H.1,mul_one] at C
  change Complex.exp (-a*(x:ℂ))*f.y x=Complex.exp (-a*(b:ℂ)) at C
  apply (mul_left_cancel₀ (Complex.exp_ne_zero (-a*(x:ℂ))))
  rw [C,← Complex.exp_add]
  congr 1
  push_cast
  dsimp [a]
  ring

end ABCFormal.PaperMeasurableTransfer
