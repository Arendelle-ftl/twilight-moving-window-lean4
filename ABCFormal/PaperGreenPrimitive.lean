import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic

/-! Weak integration by parts for an indefinite integral with an L¹
integrand. The proof uses Fubini on the triangle 0 < s < t ≤ b. -/
noncomputable section
namespace ABCFormal.PaperGreen
open Complex MeasureTheory Set Filter
open scoped Topology Interval

theorem primitive_ibp {v g d : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hv : IntegrableOn v (Ioc 0 b)) (hg : ∀ t, HasDerivAt g (d t) t)
    (hd : Continuous d) :
    (∫ s in (0:ℝ)..b, v s*(g b-g s)) =
      ∫ t in (0:ℝ)..b, (∫ s in (0:ℝ)..t, v s) * d t := by
  let S := Ioc (0:ℝ) b
  let μ := volume.restrict S
  let F := fun s t : ℝ => if s<t then v s*d t else 0
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hg' : Integrable d μ := hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h := (hv.mul_prod hg').indicator (measurableSet_lt measurable_fst measurable_snd)
    exact h.congr (ae_of_all _ (fun x => by rfl))
  have h₁ {s : ℝ} (hs : s∈S) : (∫ t, F s t ∂μ) = v s*(g b-g s) := by
    have he : F s = (Ioi s).indicator (fun t => v s*d t) := by ext; rfl
    rw [he]
    change (∫ t in S, (Ioi s).indicator _ t) = _
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hs.1.le,
      ← intervalIntegral.integral_of_le hs.2,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hg y) (hd.intervalIntegrable ..)]
  have h₂ {t : ℝ} (ht : t∈S) : (∫ s, F s t ∂μ) = (∫ s in (0:ℝ)..t, v s)*d t := by
    have he : (fun s => F s t) = (Iio t).indicator (fun s => v s*d t) := by ext; rfl
    rw [he]
    change (∫ s in S, (Iio t).indicator _ s) = _
    have hset : S ∩ Iio t = Ioo 0 t := by
      ext x
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans ht.2⟩,h.2⟩⟩
    rw [setIntegral_indicator measurableSet_Iio,hset,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le,intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb]
  calc
    _ = ∫ s, ∫ t, F s t ∂μ ∂μ := integral_congr_ae <|
      (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono fun _ hs => (h₁ hs).symm
    _ = ∫ t, ∫ s, F s t ∂μ ∂μ := integral_integral_swap hi
    _ = _ := integral_congr_ae <|
      (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono fun _ ht => h₂ ht

end ABCFormal.PaperGreen
