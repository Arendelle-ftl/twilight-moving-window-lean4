import ABCFormal.MovingUnitaryStoneBoundary
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Scalar spectral inversion tested against every measurable subset of a
finite well implies equality of the actual restricted half-line wave in L². -/
noncomputable section
namespace ABCFormal.MovingEvolution
open MeasureTheory Filter Set Complex Twilight ProfileModel
open scoped Topology

def energyPhase (E t : ℝ) := Complex.exp (-I*(E:ℂ)*(t:ℂ))

theorem energyPhase_norm (E t : ℝ) : ‖energyPhase E t‖ = 1 := by simp [energyPhase, Complex.norm_exp]

theorem well_restrict (a : ℝ) : halfLineMeasure.restrict (Ioc 0 a) = volume.restrict (Ioc 0 a) := by
  rw [halfLineMeasure, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr]
  exact fun _ hx => hx.1

theorem test_restrict {a : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hw : s ⊆ Ioc 0 a) :
    halfLineMeasure.restrict s = volume.restrict s := by
  rw [halfLineMeasure, Measure.restrict_restrict hs, inter_eq_left.mpr]
  exact fun x hx => (hw hx).1

theorem well_test_finite {a : ℝ} {s : Set ℝ} (hw : s ⊆ Ioc 0 a) : halfLineMeasure s ≠ ⊤ :=
  (measure_mono hw |>.trans_lt (measure_Ioc_lt_top (μ:=halfLineMeasure))).ne

/-- A finite spatial test requires only product L¹ of the density. -/
theorem well_ae_from_tests (a t : ℝ) (v : HalfLineSpace) (D : ℝ→ℝ→ℂ)
    (hD : Integrable (Function.uncurry D)
      ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (htests : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ioc 0 a →
      (∫ x in s, v x ∂halfLineMeasure) =
        ∫ E in Ioi (0:ℝ), energyPhase E t * ∫ x in s, D x E) :
    (v : ℝ→ℂ) =ᵐ[volume.restrict (Ioc 0 a)] fun x =>
      ∫ E in Ioi (0:ℝ), energyPhase E t * D x E := by
  let μ := volume.restrict (Ioc 0 a)
  let ν := volume.restrict (Ioi (0:ℝ))
  let F := fun x E => energyPhase E t * D x E
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply hD.norm.mono'
    · exact (show Continuous (fun v : ℝ × ℝ => energyPhase v.2 t) by unfold energyPhase; fun_prop).aestronglyMeasurable.mul hD.1
    · exact ae_of_all _ fun p => by simp [Function.uncurry,F,energyPhase_norm]
  apply Integrable.ae_eq_of_forall_setIntegral_eq
  · have h := integrableOn_Lp_of_measure_ne_top v (by norm_num) (well_test_finite (a:=a) Subset.rfl)
    rwa [IntegrableOn,well_restrict] at h
  · exact hF.integral_prod_left
  · intro s hs _
    let S := s ∩ Ioc 0 a
    have hS : MeasurableSet S := hs.inter measurableSet_Ioc
    have hSw : S ⊆ Ioc 0 a := inter_subset_right
    have hμ : μ.restrict s = volume.restrict S := Measure.restrict_restrict hs
    have hFs : Integrable (Function.uncurry F) ((μ.restrict s).prod ν) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact hF.integrableOn
    change (∫ x, v x ∂μ.restrict s) = ∫ x, ∫ E, F x E ∂ν ∂μ.restrict s
    rw [integral_integral_swap hFs, hμ, ← test_restrict hS hSw, htests S hS hSw, test_restrict hS hSw]
    congr 1
    funext E
    exact (integral_const_mul _ _).symm

/-- Spatially averaged continuum densities remain integrable. -/
theorem test_density_integrable {a : ℝ} {D : ℝ→ℝ→ℂ}
    (hD : Integrable (Function.uncurry D)
      ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioi (0 : ℝ)))))
    {s : Set ℝ} (hs : MeasurableSet s) (hw : s ⊆ Ioc 0 a) :
    IntegrableOn (fun E => ∫ x in s, D x E) (Ioi 0) := by
  let μ := volume.restrict (Ioc 0 a)
  let ν := volume.restrict (Ioi (0:ℝ))
  have he : μ.restrict s = volume.restrict s := by
    rw [Measure.restrict_restrict hs, inter_eq_left.mpr hw]
  have hi : Integrable (Function.uncurry D) ((μ.restrict s).prod ν) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hD.integrableOn
  rw [he] at hi
  exact hi.integral_prod_right

/-- Scalar undamping tested on an indicator, with its physical continuum
density identified almost everywhere. The pointwise boundary value may
have removable exceptional energies in its closed formula. -/
theorem test_evolution_from_jump (B : Barrier) (q t : ℝ) (f : HalfLineSpace) {s : Set ℝ}
    (hs : MeasurableSet s) (hw : s ⊆ Ioc 0 B.a) (J D : ℝ→ℂ)
    (hD : IntegrableOn D (Ioi 0))
    (hJ : ∀ᵐ E : ℝ, J E / (2*(Real.pi:ℂ)*I) = (Ioi (0:ℝ)).indicator D E)
    (hcompact : ∀ R : ℝ, ∃ M : ℝ, ∀ᶠ j in atTop,
      ∀ E : ℝ, |E| ≤ R → ‖scalarJump B q f (indicatorConstLp 2 hs (well_test_finite hw) (1:ℂ))
        E (stoneHeight j)‖ ≤ M)
    (hboundary : ∀ E, Tendsto (fun j => scalarJump B q f
      (indicatorConstLp 2 hs (well_test_finite hw) (1:ℂ)) E (stoneHeight j)) atTop (𝓝 (J E))) :
    (∫ x in s, halfLineUnitaryEvolution B q t f x ∂halfLineMeasure) =
      ∫ E in Ioi (0:ℝ), energyPhase E t * D E := by
  let c : ℂ := 2*(Real.pi:ℂ)*I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have heq : J =ᵐ[volume] fun E => c * (Ioi (0:ℝ)).indicator D E :=
    hJ.mono fun E he => by
      change J E = c * (Ioi (0:ℝ)).indicator D E
      rw [← he]; change J E = c * (J E / c); field_simp
  have hInt : Integrable J := ((hD.integrable_indicator measurableSet_Ioi).const_mul c).congr heq.symm
  have h := evolution_eq_boundary_jump B q f _ J hInt hcompact hboundary t
  rw [L2.inner_indicatorConstLp_one] at h
  rw [h, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [heq] with E he
  by_cases hp : E ∈ Ioi (0:ℝ)
  · rw [he,indicator_of_mem hp,indicator_of_mem hp]
    change 1 / c * (energyPhase E t * (c * D E)) = _
    field_simp
  · rw [he,indicator_of_notMem hp,indicator_of_notMem hp]; ring

end ABCFormal.MovingEvolution
