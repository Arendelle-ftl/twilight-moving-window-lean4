import ABCFormal.Volterra
import ABCFormal.PoschlODE
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A compactly prepared nonnegative state has nonzero threshold overlap with
the explicit regular spatial solution of the translated Pöschl–Teller problem. -/

noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set MeasureTheory
open scoped Topology

theorem regularValue_zero_isReal {g : ℝ} (B x : ℝ) :
    ((regularValue g B 0 x).re : ℂ) = regularValue g B 0 x := by
  let R := fun x : ℝ => realProfile g (wallArgument B x)
  let c := ∑' n : ℕ, realCoeff g (n+1)*((n:ℝ)+1)*(1/2:ℝ)^n
  have hJ (y : ℝ) : rightJost g B 0 y = (R y : ℂ) := by simp [rightJost,R,profile_zero_eq]
  have hcr : crestDerivativeSeries g 0 = (c : ℂ) := by
    simp [crestDerivativeSeries,c,Complex.ofReal_tsum,coeff_at_zero]
  have hW : wronskian g B 0 = ((R B*c : ℝ) : ℂ) := by
    simp [wronskian,hJ,hcr]
    ring
  have hval : regularValue g B 0 x =
      (((R 0*R (2*B-x) - R (2*B)*R x)/(R B*c) : ℝ) : ℂ) := by
    simp [regularValue,dirichletNumerator,hJ,hW]
  rw [hval,Complex.ofReal_re]

/-- The real part of the explicit normalized Gauss-series solution satisfies
the right-derivative initial-value problem used by the half-line comparison theorem. -/
theorem regularValue_zero_real_IVP {g : ℝ} (hg : 0 < g) (B : ℝ) :
    ∃ v : ℝ → ℝ, ABCFormal.DirichletZeroSolution (fun x => g / Real.cosh (x-B)^2)
      (fun x => (regularValue g B 0 x).re) v := by
  obtain ⟨h0,h1,v,hv⟩ := regularValue_spatial_IVP hg.le (p:=0) (by norm_num) B (wronskian_zero_ne hg B)
  have hdu (x : ℝ) : HasDerivAt (fun y => (regularValue g B 0 y).re) (v x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((hv x).1)
  have hdv (x : ℝ) : HasDerivAt (fun y => (v y).re)
      ((g / Real.cosh (x-B)^2)*(regularValue g B 0 x).re) x := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((hv x).2)
    simpa only [Function.comp_def, ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,Complex.reCLM_apply,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h
  refine ⟨fun y => (v y).re, ⟨?_,?_,?_,?_,fun x _ => (hdu x).hasDerivWithinAt,
    fun x _ => (hdv x).hasDerivWithinAt⟩⟩
  · exact (continuous_iff_continuousAt.mpr (fun x => (hdu x).continuousAt)).continuousOn
  · exact (continuous_iff_continuousAt.mpr (fun x => (hdv x).continuousAt)).continuousOn
  · simp [h0]
  · rw [(hv 0).1.unique h1,Complex.one_re]

end ABCFormal.PoschlSeries
