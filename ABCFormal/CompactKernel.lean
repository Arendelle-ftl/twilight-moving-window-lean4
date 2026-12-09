import ABCFormal.GlobalIVP
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ABCFormal.ParameterIntegral

/-! Free-exterior matching for general compact half-line potentials. The
matched Green kernel uses the solution with derivative i p at the right
interface. All formulae use energy relative to the exterior floor. -/
noncomputable section
namespace ABCFormal.Compact
open Set Filter Complex MeasureTheory
open scoped Topology

structure Transfer (V : ℝ → ℝ) where
  s : ℂ → ℝ → ℂ
  ds : ℂ → ℝ → ℂ
  c : ℂ → ℝ → ℂ
  dc : ℂ → ℝ → ℂ
  initial : ∀ z, s z 0=0 ∧ ds z 0=1 ∧ c z 0=1 ∧ dc z 0=0
  ode : ∀ z x, HasDerivAt (s z) (ds z x) x ∧
    HasDerivAt (ds z) (((V x:ℂ)-z)*s z x) x ∧
    HasDerivAt (c z) (dc z x) x ∧ HasDerivAt (dc z) (((V x:ℂ)-z)*c z x) x
  analytic : ∀ z x, 0≤x → AnalyticAt ℂ (fun w => s w x) z ∧ AnalyticAt ℂ (fun w => ds w x) z
  joint : Continuous (fun t : ℂ × ℝ => s t.1 t.2)

namespace Transfer
variable {V : ℝ → ℝ} (T : Transfer V)

theorem wronskian (z : ℂ) (x : ℝ) : T.c z x*T.ds z x - T.dc z x*T.s z x = 1 := by
  let W := fun y => T.c z y*T.ds z y - T.dc z y*T.s z y
  have hd (y : ℝ) : HasDerivAt W 0 y := by
    obtain ⟨ha,hb,hc,hd⟩ := T.ode z y
    exact ((hc.mul hb).sub (hd.mul ha)).congr_deriv (by ring)
  have h := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 0
  obtain ⟨h1,h2,h3,h4⟩ := T.initial z
  simpa [W,h1,h2,h3,h4] using h

def F (R : ℝ) (p : ℂ) := T.ds (p^2) R - I*p*T.s (p^2) R
def m (R : ℝ) (p : ℂ) := (I*p*T.c (p^2) R-T.dc (p^2) R)/T.F R p
def delta (R : ℝ) (z : ℂ) := T.ds z R^2 + z*T.s z R^2
def density (R x y : ℝ) (z : ℂ) := T.s z x*T.s z y/((Real.pi:ℂ)*T.delta R z)
def outgoing (R : ℝ) (p : ℂ) (x : ℝ) := T.c (p^2) x*T.F R p +
  T.s (p^2) x*(I*p*T.c (p^2) R-T.dc (p^2) R)
def green (R : ℝ) (p : ℂ) (x y : ℝ) := T.s (p^2) (min x y) *
  (T.c (p^2) (max x y)+T.s (p^2) (max x y)*T.m R p)

theorem outgoing_terminal (R : ℝ) (p : ℂ) :
    T.outgoing R p R = 1 ∧ HasDerivAt (T.outgoing R p) (I*p) R := by
  have W := T.wronskian (p^2) R
  constructor
  · unfold outgoing F
    linear_combination W
  · obtain ⟨hs,_,hc,_⟩ := T.ode (p^2) R
    apply ((hc.mul_const _).add (hs.mul_const _)).congr_deriv
    unfold F
    linear_combination (I*p)*W

theorem pair_eq_delta (R : ℝ) (p : ℂ) : T.F R p*T.F R (-p) = T.delta R (p^2) := by
  simp only [F,delta,neg_sq,mul_neg,neg_mul,sub_neg_eq_add]
  linear_combination (norm := ring) -(p*T.s (p^2) R)^2 * Complex.I_sq

theorem green_jump (R x y : ℝ) (p : ℂ) (hn : T.delta R (p^2)≠0) :
    (T.green R p x y-T.green R (-p) x y)/(2*(Real.pi:ℂ)*I) = p*T.density R x y (p^2) := by
  have hpair := T.pair_eq_delta R p
  obtain ⟨hp,hm⟩ := mul_ne_zero_iff.mp (hpair ▸ hn)
  have hm' : T.m R p - T.m R (-p) = 2*I*p/T.delta R (p^2) := by
    simp only [m,neg_sq,mul_neg,neg_mul]
    rw [div_sub_div _ _ hp hm,hpair]
    congr 1
    unfold F
    simp only [neg_sq,mul_neg,neg_mul,sub_neg_eq_add]
    linear_combination (2*I*p)*T.wronskian (p^2) R
  have hsub : T.green R p x y-T.green R (-p) x y =
      T.s (p^2) (min x y)*T.s (p^2) (max x y)*(T.m R p-T.m R (-p)) := by
    simp only [green,neg_sq]; ring
  rw [hsub,hm',density]
  have he : T.s (p^2) (min x y)*T.s (p^2) (max x y) = T.s (p^2) x*T.s (p^2) y := by
    rcases le_total x y with H|H <;> simp [H,mul_comm]
  rw [he]
  field_simp [hn,Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem real_zero_solution : DirichletZeroSolution V
    (fun x => (T.s 0 x).re) (fun x => (T.ds 0 x).re) := by
  obtain ⟨h0,h1,_,_⟩ := T.initial 0
  have du (x : ℝ) : HasDerivAt (fun y => (T.s 0 y).re) (T.ds 0 x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (T.ode 0 x).1
  have dv (x : ℝ) : HasDerivAt (fun y => (T.ds 0 y).re) (V x*(T.s 0 x).re) x := by
    simpa only [Function.comp_def,sub_zero,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] using!
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (T.ode 0 x).2.1
  exact ⟨(continuous_iff_continuousAt.mpr (fun x => (du x).continuousAt)).continuousOn,
    (continuous_iff_continuousAt.mpr (fun x => (dv x).continuousAt)).continuousOn,
    by simp [h0], by simp [h1],fun x _ => (du x).hasDerivWithinAt,fun x _ => (dv x).hasDerivWithinAt⟩

theorem delta_zero_ne (hV : ∀ x, 0≤x → 0≤V x) {R : ℝ} (hR : 0≤R) : T.delta R 0≠0 := by
  have h := (T.real_zero_solution.lower_bounds hV R hR).2
  have hn : T.ds 0 R ≠ 0 := by intro h0; rw [h0,Complex.zero_re] at h; linarith
  simpa [delta] using pow_ne_zero 2 hn

theorem delta_analytic {R : ℝ} (hR : 0≤R) (z : ℂ) : AnalyticAt ℂ (T.delta R) z :=
  ((T.analytic z R hR).2.pow 2).add (analyticAt_id.mul ((T.analytic z R hR).1.pow 2))

end Transfer
end ABCFormal.Compact
