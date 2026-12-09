import Twilight.ScaledModel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Local physical zeros near each fixed sine mode

A single inverse-function argument works at every simple zero of sine.  The
physical curve is then substituted into the exact scaled matching equation.
Local uniqueness does not assert that the intervening energy regions contain
no other zeros.
-/

noncomputable section
namespace Twilight
open Filter
open scoped Topology

def modeReference (a : ℂ) : BarrierParameters := ((0, 0), a)

private def modeSProjection : BarrierParameters →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)
private def modeEProjection : BarrierParameters →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)
private def modeKProjection : BarrierParameters →L[ℂ] ℂ :=
  ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ

theorem analyticAt_scaledMatching_mode (ell a : ℂ) :
    AnalyticAt ℂ (scaledMatching ell) (modeReference a) := by
  have hs : AnalyticAt ℂ (fun p : BarrierParameters => p.1.1) (modeReference a) :=
    modeSProjection.analyticAt _
  have he : AnalyticAt ℂ (fun p : BarrierParameters => p.1.2) (modeReference a) :=
    modeEProjection.analyticAt _
  have hk : AnalyticAt ℂ (fun p : BarrierParameters => p.2) (modeReference a) :=
    modeKProjection.analyticAt _
  have hr : AnalyticAt ℂ (fun p : BarrierParameters => scaledBarrierRoot p.1.1 p.2)
      (modeReference a) :=
    (analyticAt_const.sub ((hs.mul hk).pow 2)).cpow analyticAt_const
      (by simp [modeReference, Complex.slitPlane])
  have hsin := (Complex.differentiable_sin.analyticAt _).comp hk
  have hcos := (Complex.differentiable_cos.analyticAt _).comp hk
  have hlin : AnalyticAt ℂ (fun p : BarrierParameters => Complex.I * p.1.1 * p.2)
      (modeReference a) := (analyticAt_const.mul hs).mul hk
  have hcor : AnalyticAt ℂ (fun p : BarrierParameters =>
      2 * ell * p.1.1 * p.2 ^ 2 / (scaledBarrierRoot p.1.1 p.2 + 1)) (modeReference a) :=
    (((analyticAt_const.mul hs).mul (hk.pow 2)).div
      (hr.add analyticAt_const) (by simp [modeReference]))
  exact ((hr.sub hlin).mul (((hs.mul hk).mul hcos).add (hr.mul hsin))).add
    (((he.mul (hr.add hlin)).mul (((hs.mul hk).mul hcos).sub (hr.mul hsin))).mul
      ((Complex.differentiable_exp.analyticAt _).comp hcor))

theorem hasStrictFDerivAt_scaledMatching_mode (ell a : ℂ)
    (ha : Complex.sin a = 0) :
    HasStrictFDerivAt (scaledMatching ell)
      (Complex.cos a • (a • modeSProjection + modeKProjection)) (modeReference a) := by
  have hs : HasStrictFDerivAt (fun p : BarrierParameters => p.1.1)
      modeSProjection (modeReference a) := hasStrictFDerivAt_fst.fst
  have he : HasStrictFDerivAt (fun p : BarrierParameters => p.1.2)
      modeEProjection (modeReference a) := hasStrictFDerivAt_fst.snd
  have hk : HasStrictFDerivAt (fun p : BarrierParameters => p.2)
      modeKProjection (modeReference a) := hasStrictFDerivAt_snd
  have hsk : HasStrictFDerivAt (fun p : BarrierParameters => p.1.1 * p.2)
      (a • modeSProjection) (modeReference a) := by
    exact (hs.mul hk).congr_fderiv (g' := a • modeSProjection)
      (by apply ContinuousLinearMap.ext; intro p; simp [modeReference])
  have hinner : HasStrictFDerivAt (fun p : BarrierParameters => 1 - (p.1.1 * p.2)^2)
      (0 : BarrierParameters →L[ℂ] ℂ) (modeReference a) := by
    have h := (hasStrictFDerivAt_const (𝕜 := ℂ) (1 : ℂ) (modeReference a)).sub (hsk.mul hsk)
    simpa only [pow_two, Pi.sub_def, Pi.mul_def] using h.congr_fderiv (g' := (0 : BarrierParameters →L[ℂ] ℂ))
      (by apply ContinuousLinearMap.ext; intro p; simp [modeReference])
  have hr : HasStrictFDerivAt (fun p : BarrierParameters => scaledBarrierRoot p.1.1 p.2)
      (0 : BarrierParameters →L[ℂ] ℂ) (modeReference a) := by
    have h := hinner.cpow (hasStrictFDerivAt_const (𝕜 := ℂ) (1 / 2 : ℂ) (modeReference a))
      (by simp [modeReference, Complex.slitPlane])
    exact h.congr_fderiv (g' := (0 : BarrierParameters →L[ℂ] ℂ)) (by
      apply ContinuousLinearMap.ext; intro p
      simp only [add_apply, smul_apply,
        zero_apply, smul_eq_mul, mul_zero, add_zero])
  have hsin : HasStrictFDerivAt (fun p : BarrierParameters => Complex.sin p.2)
      (Complex.cos a • modeKProjection) (modeReference a) := by
    exact ((Complex.hasStrictDerivAt_sin a).comp_hasStrictFDerivAt
      (modeReference a) hk).congr_fderiv (g' := Complex.cos a • modeKProjection)
        (by apply ContinuousLinearMap.ext; intro p; rfl)
  have hcos : HasStrictFDerivAt (fun p : BarrierParameters => Complex.cos p.2)
      (0 : BarrierParameters →L[ℂ] ℂ) (modeReference a) := by
    exact ((Complex.hasStrictDerivAt_cos a).comp_hasStrictFDerivAt
      (modeReference a) hk).congr_fderiv (g' := (0 : BarrierParameters →L[ℂ] ℂ))
        (by apply ContinuousLinearMap.ext; intro p; simp [ha])
  have hmain := (hr.sub (hsk.const_mul Complex.I)).mul
    ((hsk.mul hcos).add (hr.mul hsin))
  have hmain' := hmain.congr_fderiv
    (g' := Complex.cos a • (a • modeSProjection + modeKProjection)) (by
      apply ContinuousLinearMap.ext; intro p
      simp [modeReference, ha])
  have hinv := (hasStrictDerivAt_inv (by simp [modeReference] :
    scaledBarrierRoot (modeReference a).1.1 (modeReference a).2 + 1 ≠ 0)).comp_hasStrictFDerivAt
      (modeReference a) (hr.add_const 1)
  have hcor := ((hs.const_mul (2 * ell)).mul (hk.mul hk)).mul hinv
  have hsmall := ((he.mul (hr.add (hsk.const_mul Complex.I))).mul
    ((hsk.mul hcos).sub (hr.mul hsin)))
  have hsmall' := hsmall.congr_fderiv (g' := (0 : BarrierParameters →L[ℂ] ℂ))
    (by apply ContinuousLinearMap.ext; intro p; simp [modeReference, ha])
  have hfinal := hmain'.add (hsmall'.mul hcor.cexp)
  have hfinal' := hfinal.congr_fderiv
    (g' := Complex.cos a • (a • modeSProjection + modeKProjection)) (by
      apply ContinuousLinearMap.ext; intro p
      simp only [add_apply,
        smul_apply, zero_apply,
        modeReference, scaledBarrierRoot_zero, ha, smul_eq_mul,
        zero_mul, mul_zero, zero_add, add_zero, sub_zero,
        mul_one, Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply])
  convert hfinal' using 1
  funext p
  simp only [scaledMatching, mul_assoc, pow_two, Function.comp_def, div_eq_mul_inv,
    Pi.mul_apply, Pi.add_apply, Pi.sub_apply]

def modeAugmentedDerivative (a : ℂ) (hc : Complex.cos a ≠ 0) :
    BarrierParameters ≃L[ℂ] BarrierParameters where
  toFun p := (p.1, Complex.cos a * (a * p.1.1 + p.2))
  invFun p := (p.1, p.2 / Complex.cos a - a * p.1.1)
  map_add' p r := by ext <;> simp; ring
  map_smul' z p := by ext <;> simp; ring
  left_inv p := by ext <;> simp [hc]
  right_inv p := by
    ext <;> simp
    field_simp [hc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Twilight
