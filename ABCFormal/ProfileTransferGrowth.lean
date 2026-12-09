import ABCFormal.ProfileTransfer
import Mathlib.Analysis.SpecificLimits.Basic

/-! Convexity, positive spectral growth and boundary slopes of the actual
Neumann zero-energy column through a finite-jump, nonnegative barrier. -/
noncomputable section
namespace ABCFormal.ProfileTransfer
open Set Filter MeasureTheory
open scoped Topology Interval

/-- The physical Neumann column is computed by carrying (1,0) across every
interface at the given height. -/
def neumann {U : ℝ → ℝ} (hU : FiniteProfile U) (q : ℝ) :
    Column (fun t => q^2*U t) :=
  Classical.choose ((hU.scale (q^2)).column 0 (fun _ => 1) (fun _ => 0)
    (fun _ => analyticAt_const) (fun _ => analyticAt_const))

theorem neumann_initial {U : ℝ → ℝ} (hU : FiniteProfile U) (q : ℝ) (z : ℂ) :
    (neumann hU q).y z 0 = 1 ∧ (neumann hU q).v z 0 = 0 :=
  Classical.choose_spec ((hU.scale (q^2)).column 0 (fun _ => 1) (fun _ => 0)
    (fun _ => analyticAt_const) (fun _ => analyticAt_const)) z

def c {U : ℝ → ℝ} (h : FiniteProfile U) (q x : ℝ) : ℝ := ((neumann h q).y 0 x).re
def v {U : ℝ → ℝ} (h : FiniteProfile U) (q x : ℝ) : ℝ := ((neumann h q).v 0 x).re

theorem continuous_c {U : ℝ → ℝ} (h : FiniteProfile U) (q : ℝ) :
    Continuous (c h q) := Complex.continuous_re.comp ((neumann h q).cy 0)
theorem continuous_v {U : ℝ → ℝ} (h : FiniteProfile U) (q : ℝ) :
    Continuous (v h q) := Complex.continuous_re.comp ((neumann h q).cv 0)
theorem c_zero {U : ℝ → ℝ} (h : FiniteProfile U) (q : ℝ) : c h q 0 = 1 := by
  simp [c,(neumann_initial h q 0).1]
theorem v_zero {U : ℝ → ℝ} (h : FiniteProfile U) (q : ℝ) : v h q 0 = 0 := by
  simp [v,(neumann_initial h q 0).2]

theorem c_right {U : ℝ → ℝ} (h : FiniteProfile U) (q x : ℝ) :
    HasDerivWithinAt (c h q) (v h q x) (Ici x) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x ((neumann h q).dy 0 x)

theorem v_right {U : ℝ → ℝ} (h : FiniteProfile U) (q x : ℝ) :
    HasDerivWithinAt (v h q) (q^2*U x*c h q x) (Ici x) x := by
  simpa only [v,c,Function.comp_def,Complex.reCLM_apply,sub_zero,Complex.re_ofReal_mul] using!
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x ((neumann h q).dv 0 x)

/-- One-sided differential inequalities suffice on an interval and therefore
allow the second derivative to jump across interfaces. -/
theorem growth_mono {f d : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt f (d x) (Ici x) x)
    (hp : ∀ x ∈ Ico a b, 0 ≤ d x) : MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  exact image_le_of_deriv_right_le_deriv_boundary (f:=fun _ => f x) (f':=fun _ => 0)
    (a:=x) (b:=y) continuousOn_const (fun _ _ => hasDerivWithinAt_const ..) le_rfl
    (hf.mono (Icc_subset_Icc hx.1 hy.2))
    (fun t ht => hd _ ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩)
    (fun t ht => hp _ ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩) (right_mem_Icc.mpr hxy)

variable {U : ℝ → ℝ} (h : FiniteProfile U) {D : ℝ}
variable (hU : ∀ x ∈ Icc 0 D, 0 ≤ U x)

include hU

theorem positive_monotone (q : ℝ) :
    (∀ x ∈ Icc 0 D, 1 ≤ c h q x) ∧
    (∀ x ∈ Icc 0 D, 0 ≤ v h q x) ∧
    MonotoneOn (c h q) (Icc 0 D) ∧ MonotoneOn (v h q) (Icc 0 D) := by
  classical
  let y := c h q
  let d := v h q
  have hproduct : MonotoneOn (fun x => y x * d x) (Icc 0 D) := by
    apply growth_mono ((continuous_c h q).mul (continuous_v h q)).continuousOn
      (fun x _ => (c_right h q x).mul (v_right h q x))
    intro x hx
    change 0 ≤ v h q x * v h q x + c h q x * (q^2*U x*c h q x)
    nlinarith [sq_nonneg (v h q x),
      mul_nonneg (mul_nonneg (sq_nonneg q) (hU x ⟨hx.1,hx.2.le⟩)) (sq_nonneg (c h q x))]
  have hpd (x : ℝ) (hx : x ∈ Icc 0 D) : 0 ≤ y x*d x := by
    have hm := hproduct (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
    simpa [y,d,c_zero,v_zero] using hm
  have hsq : MonotoneOn (fun x => y x*y x) (Icc 0 D) := by
    apply growth_mono ((continuous_c h q).mul (continuous_c h q)).continuousOn
      (fun x _ => (c_right h q x).mul (c_right h q x))
    intro x hx
    have hp := hpd x ⟨hx.1,hx.2.le⟩
    dsimp [y,d] at hp ⊢
    linarith only [hp,mul_comm (v h q x) (c h q x)]
  have hs (x : ℝ) (hx : x ∈ Icc 0 D) : 1 ≤ y x*y x := by
    simpa [y,c_zero] using hsq (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  have hy (x : ℝ) (hx : x ∈ Icc 0 D) : 0 < y x := by
    by_contra! hle
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hx.1 (continuous_c h q).continuousOn
      (show (0:ℝ) ∈ Icc (y x) (y 0) from ⟨hle, by simp [y,c_zero]⟩)
    have hh := hs u ⟨hu.1,hu.2.trans hx.2⟩
    change y u = 0 at he
    norm_num [he] at hh
  have hd (x : ℝ) (hx : x ∈ Icc 0 D) : 0 ≤ d x :=
    nonneg_of_mul_nonneg_right (hpd x hx) (hy x hx)
  have hm : MonotoneOn y (Icc 0 D) := growth_mono (continuous_c h q).continuousOn
    (fun x _ => c_right h q x) (fun x hx => hd x ⟨hx.1,hx.2.le⟩)
  refine ⟨fun x hx => ?_,hd,hm,?_⟩
  · simpa [y,c_zero] using hm (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  · apply growth_mono (continuous_v h q).continuousOn (fun x _ => v_right h q x)
    intro x hx
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hU x ⟨hx.1,hx.2.le⟩))
      (hy x ⟨hx.1,hx.2.le⟩).le

/-- Integral lower bound for the derivative, starting from any spatial point. -/
theorem slope_gain (q : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D) :
    q^2 * c h q s * (∫ x in s..t, U x) ≤ v h q t - v h q s := by
  let P := fun x => ∫ u in s..x, U u
  have hP : Continuous P := intervalIntegral.continuous_primitive h.intervalIntegrable s
  have hdP (x : ℝ) : HasDerivWithinAt P (U x) (Ici x) x :=
    intervalIntegral.integral_hasDerivWithinAt_right (s:=Ici x) (t:=Ioi x)
      (h.intervalIntegrable s x) h.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      ((h.rightContinuous x).mono Ioi_subset_Ici_self)
  have hm : MonotoneOn (fun x => v h q x - (q^2*c h q s)*P x) (Icc s t) := by
    apply growth_mono ((continuous_v h q).sub (continuous_const.mul hP)).continuousOn
      (fun x _ => (v_right h q x).sub ((hdP x).const_mul _))
    intro x hx
    have hcx := (positive_monotone h hU q).2.2.1
      (show s ∈ Icc 0 D from ⟨hs,hst.trans ht⟩) ⟨hs.trans hx.1,hx.2.le.trans ht⟩ hx.1
    have hux := hU x ⟨hs.trans hx.1,hx.2.le.trans ht⟩
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg q) hux) (sub_nonneg.mpr hcx)]
  have hh := hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  simp [P] at hh
  linarith

theorem convex_chord (q : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D) :
    (t-s)*v h q s ≤ c h q t - c h q s ∧
    c h q t - c h q s ≤ (t-s)*v h q t := by
  have hv := (positive_monotone h hU q).2.2.2
  have h₁ : MonotoneOn (fun x => c h q x - x*v h q s) (Icc s t) := by
    apply growth_mono ((continuous_c h q).sub (continuous_id.mul continuous_const)).continuousOn
      (fun x _ => (c_right h q x).sub ((hasDerivWithinAt_id x (Ici x)).mul_const _))
    intro x hx
    simpa using sub_nonneg.mpr (hv ⟨hs,hst.trans ht⟩ ⟨hs.trans hx.1,hx.2.le.trans ht⟩ hx.1)
  have h₂ : MonotoneOn (fun x => x*v h q t - c h q x) (Icc s t) := by
    apply growth_mono ((continuous_id.mul continuous_const).sub (continuous_c h q)).continuousOn
      (fun x _ => ((hasDerivWithinAt_id x (Ici x)).mul_const _).sub (c_right h q x))
    intro x hx
    simpa using sub_nonneg.mpr (hv ⟨hs.trans hx.1,hx.2.le.trans ht⟩ ⟨hs.trans hst,ht⟩ hx.2.le)
  have a := h₁ (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  have b := h₂ (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  dsimp only at a b
  constructor <;> nlinarith only [a,b]

/-- Every positive-mass subinterval forces spatial separation in the
zero-energy column, even for a profile flat to all orders at its ends. -/
theorem ratio_tendsto (mass : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ D → 0 < ∫ x in s..t, U x)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ D) :
    Tendsto (fun q => c h q s / c h q t) atTop (𝓝 0) := by
  let m := (s+t)/2
  have hsm : s < m := by dsimp [m]; linarith
  have hmt : m < t := by dsimp [m]; linarith
  let I := ∫ x in s..m, U x
  have hI : 0 < I := mass s m hs hsm (hmt.le.trans ht)
  let k := (t-m)*I
  have hk : 0 < k := mul_pos (sub_pos.mpr hmt) hI
  have bounds (q : ℝ) : 0 < c h q s ∧ 0 < c h q t ∧ c h q s*(1+q^2*k) ≤ c h q t := by
    obtain ⟨hy,hv,hm,_⟩ := positive_monotone h hU q
    have h₁ := slope_gain h hU q hs hsm.le (hmt.le.trans ht)
    have h₂ := (convex_chord h hU q (hs.trans hsm.le) hmt.le ht).1
    have h₃ := hm ⟨hs,hst.le.trans ht⟩ ⟨hs.trans hsm.le,hmt.le.trans ht⟩ hsm.le
    have h₄ := hv s ⟨hs,hst.le.trans ht⟩
    have h₅ : q^2*c h q s*I ≤ v h q m := by dsimp [I]; linarith
    refine ⟨zero_lt_one.trans_le (hy s ⟨hs,hst.le.trans ht⟩),
      zero_lt_one.trans_le (hy t ⟨hs.trans hst.le,ht⟩),?_⟩
    dsimp [k]
    nlinarith only [mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr hmt.le),h₂,h₃]
  have hg : Tendsto (fun q : ℝ => 1+q^2*k) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop (n:=2) (by decide)).atTop_mul_const hk)
  apply squeeze_zero (fun q => div_nonneg (bounds q).1.le (bounds q).2.1.le)
    (g:=fun q => (1+q^2*k)⁻¹) _
    (tendsto_inv_atTop_zero.comp hg)
  intro q
  have hpos : 0 < 1+q^2*k := by positivity
  rw [div_le_iff₀ (bounds q).2.1,← div_eq_inv_mul, le_div_iff₀ hpos]
  exact (bounds q).2.2

end ABCFormal.ProfileTransfer
