import ABCFormal.AnalyticTransfer
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Relative perturbation of the Neumann transfer column on a fixed barrier.
All ODEs below only require right derivatives in the open interval. -/
noncomputable section
namespace ABCFormal.ProfileEnergy
open Set Filter MeasureTheory
open scoped Topology Interval

/-- Row integral of the positive kernel for the relative ODE. -/
def row (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t, (c u / c t)^2

theorem row_nonneg {c : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ row c t :=
  intervalIntegral.integral_nonneg_of_forall ht fun _ => sq_nonneg _

theorem row_cont {c : ℝ → ℝ} (hc : Continuous c) {D : ℝ}
    (hp : ∀ x ∈ Icc 0 D, 0 < c x) : ContinuousOn (row c) (Icc 0 D) := by
  have he : row c = fun t => (∫ u in (0:ℝ)..t, (c u)^2)/(c t)^2 := by
    funext t
    simp only [row,div_pow, intervalIntegral.integral_div]
  rw [he]
  exact (intervalIntegral.continuous_primitive (fun a b => (hc.pow 2).intervalIntegrable a b) 0
    |>.continuousOn).div (hc.pow 2).continuousOn fun x hx => pow_ne_zero _ (hp x hx).ne'

theorem row_le {D t : ℝ} (ht : t ∈ Icc 0 D) {c : ℝ → ℝ} (hc : Continuous c)
    (hp : ∀ x ∈ Icc 0 D, 0 < c x) (hm : MonotoneOn c (Icc 0 D)) : row c t ≤ t := by
  have hi := intervalIntegral.integral_mono_on (μ:=volume) ht.1
    (((hc.div_const _).pow 2).intervalIntegrable (μ:=volume) 0 t)
    (intervalIntegrable_const (b:=t) (c:=(1:ℝ))) (fun u hu => by
      have hu' : u∈Icc 0 D := ⟨hu.1,hu.2.trans ht.2⟩
      have h1 : c u / c t ≤ 1 := (div_le_one (hp t ht)).mpr (hm hu' ht hu.2)
      have h0 := div_nonneg (hp u hu').le (hp t ht).le
      exact (sq_le_one_iff₀ h0).mpr h1)
  simpa [row] using hi

/-- Strictly ordered pointwise growth of the zero column implies small row
mass. The equality u=t is an endpoint of measure zero. -/
theorem row_tendsto {D t : ℝ} (ht : t ∈ Icc 0 D) {c : ℝ → ℝ → ℝ}
    (hc : ∀ q, Continuous (c q))
    (hp : ∀ q x, x ∈ Icc 0 D → 0 < c q x)
    (hm : ∀ q, MonotoneOn (c q) (Icc 0 D))
    (hg : ∀ u ∈ Icc 0 D, ∀ v ∈ Icc 0 D, u < v →
      Tendsto (fun q => c q u / c q v) atTop (𝓝 0)) :
    Tendsto (fun q => row (c q) t) atTop (𝓝 0) := by
  have H := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (l:=atTop) (a:=0) (b:=t) (f:=fun _ : ℝ => (0:ℝ))
    (F:=fun q u => (c q u/c q t)^2) (fun _ => (1:ℝ))
    (Eventually.of_forall fun q => (((hc q).div_const _).pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun q => ae_of_all _ fun u hu => by
      rw [uIoc_of_le ht.1] at hu
      have hu' : u ∈ Icc 0 D := ⟨hu.1.le,hu.2.trans ht.2⟩
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff₀ (div_nonneg (hp q u hu').le (hp q t ht).le)).mpr
        ((div_le_one (hp q t ht)).mpr (hm q hu' ht hu.2)))
    (intervalIntegrable_const) (by
      have HN : ∀ᵐ u : ℝ ∂volume, u ≠ t := by simp [ae_iff]
      filter_upwards [HN] with u hne hu
      rw [uIoc_of_le ht.1] at hu
      simpa using (hg u ⟨hu.1.le,hu.2.trans ht.2⟩ t ht (lt_of_le_of_ne hu.2 hne)).pow 2)
  simpa [row] using H

/-- The two-dimensional kernel mass tends to zero by a second dominated
convergence argument. No rate, gap or uniform pointwise bound is assumed. -/
theorem mass_tendsto {D : ℝ} (hD : 0 ≤ D) {c : ℝ → ℝ → ℝ}
    (hc : ∀ q, Continuous (c q))
    (hp : ∀ q x, x ∈ Icc 0 D → 0 < c q x)
    (hm : ∀ q, MonotoneOn (c q) (Icc 0 D))
    (hg : ∀ u ∈ Icc 0 D, ∀ v ∈ Icc 0 D, u < v →
      Tendsto (fun q => c q u / c q v) atTop (𝓝 0)) :
    Tendsto (fun q => ∫ t in (0:ℝ)..D, row (c q) t) atTop (𝓝 0) := by
  have H := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (l:=atTop) (a:=0) (b:=D) (f:=fun _ : ℝ => (0:ℝ))
    (F:=fun q => row (c q)) (fun _ => D)
    (Eventually.of_forall fun q => by
      rw [uIoc_of_le hD]
      exact ((row_cont (hc q) (hp q)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Eventually.of_forall fun q => ae_of_all _ fun t ht => by
      rw [uIoc_of_le hD] at ht
      rw [Real.norm_eq_abs,abs_of_nonneg (row_nonneg ht.1.le)]
      exact (row_le (Ioc_subset_Icc_self ht) (hc q) (hp q) (hm q)).trans ht.2)
    (intervalIntegrable_const)
    (ae_of_all _ fun t ht => by
      rw [uIoc_of_le hD] at ht
      exact row_tendsto (Ioc_subset_Icc_self ht) hc hp hm hg)
  simpa using H

/-- Right-sided initial value problem for a zero Neumann column and its
complex-energy counterpart. Affine continuation outside the interval is
harmless. Piecewise continuous potentials need no differentiability at jumps. -/
structure Pair (V : ℝ → ℝ) (z : ℂ) (D : ℝ) (c v : ℝ → ℝ) (w j : ℝ → ℂ) : Prop where
  c_cont : Continuous c
  v_cont : Continuous v
  w_cont : Continuous w
  j_cont : Continuous j
  c_zero : c 0 = 1
  v_zero : v 0 = 0
  w_zero : w 0 = 1
  j_zero : j 0 = 0
  real_right : ∀ x ∈ Ioo 0 D, HasDerivWithinAt c (v x) (Ioi x) x ∧
    HasDerivWithinAt v (V x*c x) (Ioi x) x
  complex_right : ∀ x ∈ Ioo 0 D, HasDerivWithinAt w (j x) (Ioi x) x ∧
    HasDerivWithinAt j (((V x:ℂ)-z)*w x) (Ioi x) x

namespace Pair
variable {V : ℝ → ℝ} {z : ℂ} {D : ℝ} {c v : ℝ → ℝ} {w j : ℝ → ℂ}
    (h : Pair V z D c v w j)

def ratio (w : ℝ → ℂ) (c : ℝ → ℝ) (x : ℝ) := w x / (c x : ℂ)
def slope (w j : ℝ → ℂ) (c v : ℝ → ℝ) (x : ℝ) :=
  (j x*(c x:ℂ)-w x*(v x:ℂ))/(c x:ℂ)^2

include h

theorem ratio_cont (hp : ∀ x∈Icc 0 D, 0<c x) : ContinuousOn (ratio w c) (Icc 0 D) :=
  h.w_cont.continuousOn.div (Complex.continuous_ofReal.comp h.c_cont).continuousOn
    (fun x hx => Complex.ofReal_ne_zero.mpr (hp x hx).ne')

theorem slope_cont (hp : ∀ x∈Icc 0 D, 0<c x) : ContinuousOn (slope w j c v) (Icc 0 D) :=
  ((h.j_cont.mul (Complex.continuous_ofReal.comp h.c_cont)).sub
    (h.w_cont.mul (Complex.continuous_ofReal.comp h.v_cont))).continuousOn.div
    (((Complex.continuous_ofReal.comp h.c_cont).pow 2).continuousOn)
    (fun x hx => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hp x hx).ne'))

theorem ratio_right (hp : ∀ x∈Icc 0 D, 0<c x) {x : ℝ} (hx : x ∈ Ioo 0 D) :
    HasDerivWithinAt (ratio w c) (slope w j c v x) (Ioi x) x := by
  have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x (h.real_right x hx).1
  exact ((h.complex_right x hx).1.div hr (Complex.ofReal_ne_zero.mpr (hp x (Ioo_subset_Icc_self hx)).ne')).congr_deriv
    (by simp [slope,Complex.ofRealCLM_apply])

theorem slope_identity {t : ℝ} (ht : t ∈ Icc 0 D) :
    slope w j c v t = -z * (∫ u in (0:ℝ)..t, (c u:ℂ)*w u)/(c t:ℂ)^2 := by
  let W := fun x : ℝ => j x*(c x:ℂ)-w x*(v x:ℂ)
  have hc := Complex.continuous_ofReal.comp h.c_cont
  have hv := Complex.continuous_ofReal.comp h.v_cont
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f:=W)
    (f':=fun u => -z*((c u:ℂ)*w u)) ht.1
    ((h.j_cont.mul hc).sub (h.w_cont.mul hv)).continuousOn (fun x hx => by
      have hx' : x ∈ Ioo 0 D := ⟨hx.1,hx.2.trans_le ht.2⟩
      obtain ⟨hc',hv'⟩ := h.real_right x hx'
      obtain ⟨hw',hj'⟩ := h.complex_right x hx'
      have hc'' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x hc'
      have hv'' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x hv'
      exact ((hj'.mul hc'').sub (hw'.mul hv'')).congr_deriv (by
        simp only [Function.comp_apply,Complex.ofRealCLM_apply,Complex.ofReal_mul];ring))
    ((continuous_const.mul (hc.mul h.w_cont)).intervalIntegrable 0 t)
  simp only [W,h.j_zero,h.c_zero,h.w_zero,h.v_zero,Complex.ofReal_one,Complex.ofReal_zero,
    zero_mul,one_mul,sub_zero,intervalIntegral.integral_const_mul] at he
  exact congrArg (fun a : ℂ => a/(c t:ℂ)^2) he.symm

theorem slope_bound (hp : ∀ x∈Icc 0 D, 0<c x) {M : ℝ}
    (hb : ∀ x∈Icc 0 D, ‖ratio w c x‖ ≤ M) {t : ℝ} (ht : t ∈ Icc 0 D) :
    ‖slope w j c v t‖ ≤ ‖z‖ * M * row c t := by
  have hct := hp t ht
  have hc := Complex.continuous_ofReal.comp h.c_cont
  have hi : ‖∫ u in (0:ℝ)..t, (c u:ℂ)*w u‖ ≤ (∫ u in (0:ℝ)..t, (c u)^2) * M := by
    apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on ht.1 ((hc.mul h.w_cont).norm.intervalIntegrable _ _)
      (((h.c_cont.pow 2).mul continuous_const).intervalIntegrable _ _)
    intro u hu
    have hu' : u∈Icc 0 D := ⟨hu.1,hu.2.trans ht.2⟩
    have hcu := hp u hu'
    have huM := hb u hu'
    simp only [ratio,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hcu] at huM
    change ‖(c u:ℂ)*w u‖ ≤ (c u)^2 * M
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hcu]
    nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hcu).mp huM) hcu.le]
  rw [h.slope_identity ht,norm_div,norm_mul,norm_neg,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hct,row]
  simp only [div_pow,intervalIntegral.integral_div]
  calc
    _ ≤ ‖z‖*((∫ u in (0:ℝ)..t, c u^2)*M)/c t^2 := by gcongr
    _ = _ := by ring

theorem displacement_bound (hp : ∀ x∈Icc 0 D, 0<c x) {M : ℝ}
    (hb : ∀ x∈Icc 0 D, ‖ratio w c x‖ ≤ M) {x : ℝ} (hx : x ∈ Icc 0 D) :
    ‖ratio w c x-1‖ ≤ ‖z‖*M*(∫ t in (0:ℝ)..D, row c t) := by
  have hD := hx.1.trans hx.2
  have hsub : Icc 0 x ⊆ Icc 0 D := Icc_subset_Icc_right hx.2
  have hrc := h.ratio_cont hp
  have hsc := h.slope_cont hp
  have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1 (hrc.mono hsub)
    (fun t ht => h.ratio_right hp ⟨ht.1,ht.2.trans_le hx.2⟩)
    ((hsc.mono hsub).intervalIntegrable_of_Icc hx.1)
  have h0 : ratio w c 0 = 1 := by simp [ratio,h.w_zero,h.c_zero]
  rw [← h0,← H]
  apply (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
  have hr := row_cont h.c_cont hp
  have h1 := intervalIntegral.integral_mono_on (μ:=volume) hx.1
    ((hsc.norm.mono hsub).intervalIntegrable_of_Icc hx.1)
    ((continuousOn_const.mul (hr.mono hsub)).intervalIntegrable_of_Icc hx.1)
    (fun t ht => h.slope_bound hp hb (hsub ht))
  simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at h1
  apply h1.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hb x hx)))
  apply intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 _
    (hr.intervalIntegrable_of_Icc hD)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  exact row_nonneg ht.1.le

/-- Both quantitative estimates use the actual Volterra mass rather than
assuming a uniform perturbation estimate. -/
theorem estimates (hp : ∀ x∈Icc 0 D, 0<c x) (hD : 0 ≤ D)
    (hs : ‖z‖*(∫ t in (0:ℝ)..D, row c t) ≤ 1/2) {x : ℝ} (hx : x ∈ Icc 0 D) :
    ‖ratio w c x-1‖ ≤ 2*‖z‖*(∫ t in (0:ℝ)..D, row c t) ∧
    ‖slope w j c v D‖ ≤ 2*‖z‖*row c D := by
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hD⟩ (h.ratio_cont hp).norm
  have hm' := h.displacement_bound hp (fun _ ht => hmax ht) hm
  have hd := norm_sub_norm_le (ratio w c m) (1:ℂ)
  rw [norm_one] at hd
  have h2 : ‖ratio w c m‖ ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg (ratio w c m))]
  have hb : ∀ t∈Icc 0 D, ‖ratio w c t‖ ≤ 2 := fun _ ht => (hmax ht).trans h2
  rw [mul_comm 2 ‖z‖]
  exact ⟨h.displacement_bound hp hb hx, h.slope_bound hp hb (right_mem_Icc.mpr hD)⟩
end Pair
end ABCFormal.ProfileEnergy
