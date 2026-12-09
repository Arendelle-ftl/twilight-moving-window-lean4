import ABCFormal.PaperPositiveStone
import ABCFormal.MovingBoundaryObservation

/-! Reconstruction from spatial indicator tests of a continuous well
representative of an evolved Hilbert vector. A single integrable majorant
controls the positive energy ray at every location in the closed well. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Set Filter MeasureTheory Complex Twilight MovingEvolution
open scoped Topology Interval ENNReal

theorem density_observation {D : ℝ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry D) (Icc (0:ℝ) 1 ×ˢ Ici 0))
    (high : ∃ R C : ℝ, 1≤R ∧ 0≤C ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ E≥R, ‖D x E‖ ≤ C/E^2) :
    Integrable (Function.uncurry D) ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) ∧
    ∀ t : ℝ, ContinuousOn (fun x => ∫ E in Ioi (0:ℝ),energyPhase E t*D x E) (Icc (0:ℝ) 1) := by
  obtain ⟨R,C,hR,hC,H⟩ := high
  have hRp := zero_lt_one.trans_le hR
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a:=0) (b:=R))).exists_bound_of_continuousOn
    (hc.mono (fun u hu => ⟨hu.1,hu.2.1⟩) :
      ContinuousOn (Function.uncurry D) (Icc (0:ℝ) 1 ×ˢ Icc 0 R))
  let b := fun E : ℝ => if E≤R then M else C*E^(-(2:ℝ))
  have hi : IntegrableOn b (Ioi (0:ℝ)) := by
    rw [←Ioc_union_Ioi_eq_Ioi hRp.le,integrableOn_union]
    constructor
    · apply ((intervalIntegrable_const (μ:=volume) (a:=0) (b:=R) (c:=M)).1).congr_fun _ measurableSet_Ioc
      intro E hE; simp [b,hE.2]
    · have hf : IntegrableOn (fun E : ℝ => C*E^(-(2:ℝ))) (Ioi R) :=
        (integrableOn_Ioi_rpow_of_lt (a:= -(2:ℝ)) (by norm_num) hRp).const_mul C
      apply hf.congr_fun _ measurableSet_Ioi
      intro E hE; simp [b,not_le_of_gt (show R<E from hE)]
  have hbound (x : ℝ) (hx : x∈Icc (0:ℝ) 1) (E : ℝ) (hE : 0<E) : ‖D x E‖ ≤ b E := by
    by_cases h : E≤R
    · simpa only [b,ite_eq_left h,Function.uncurry] using hM (x,E) ⟨hx,hE.le,h⟩
    · simpa [b,h,Real.rpow_neg hE.le,Real.rpow_two,div_eq_mul_inv] using H x hx E (le_of_not_ge h)
  constructor
  · have hb := (integrable_const (μ:=volume.restrict (Ioc (0:ℝ) 1)) (c:=(1:ℝ))).mul_prod hi
    simp only [one_mul] at hb
    apply hb.mono'
    · rw [Measure.prod_restrict]
      exact (hc.mono (fun y hy => ⟨Ioc_subset_Icc_self hy.1,(show 0<y.2 from hy.2).le⟩) :
        ContinuousOn (Function.uncurry D) (Ioc (0:ℝ) 1 ×ˢ Ioi (0:ℝ))).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioi)
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (μ:=volume.prod volume) (measurableSet_Ioc.prod measurableSet_Ioi)]
        with u hu
      exact hbound u.1 (Ioc_subset_Icc_self hu.1) u.2 hu.2
  · intro t
    have ph : Continuous (fun E : ℝ => energyPhase E t) := by unfold energyPhase; fun_prop
    refine continuousOn_of_dominated (F:=fun x E => energyPhase E t*D x E) (bound:=b) ?_ ?_ hi ?_
    · intro x hx
      have hd : ContinuousOn (D x) (Ioi 0) :=
        ContinuousOn.comp (g:=Function.uncurry D) (f:=fun E : ℝ => (x,E)) hc
          (continuous_const.prodMk continuous_id).continuousOn (fun E hE => ⟨hx,le_of_lt (show 0<E from hE)⟩)
      exact (ph.continuousOn.mul hd).aestronglyMeasurable measurableSet_Ioi
    · intro x hx
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with E hE
      simpa only [norm_mul,energyPhase_norm,one_mul] using hbound x hx E hE
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with E hE
      have hd : ContinuousOn (fun x => D x E) (Icc (0:ℝ) 1) :=
        ContinuousOn.comp (g:=Function.uncurry D) (f:=fun x : ℝ => (x,E)) hc
          (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,le_of_lt (show 0<E from hE)⟩)
      exact continuousOn_const.mul hd

/-- A square-root spectral density reconstructs the continuous well
representative, once the finite spatial tests have been identified. -/
theorem unitary_well_representative (B : DirichletFamily) (q : ℝ)
    (f : HalfLineSpace) (F : ℝ → ℂ → ℂ)
    (hc : ContinuousOn (fun v : ℝ×ℝ => energySqrt (v.2:ℂ)*F v.1 v.2) (Icc 0 1 ×ˢ Ici 0))
    (high : ∃ R C : ℝ, 1≤R ∧ 0≤C ∧ ∀ x∈Icc (0:ℝ) 1, ∀ E≥R, ‖energySqrt (E:ℂ)*F x E‖ ≤ C/E^2)
    (tested : ∀ D : Set ℝ, ∀ hd : MeasurableSet D, ∀ hsub : D ⊆ Ioc 0 1, ∀ t : ℝ,
      @inner ℂ _ _ (indicatorConstLp 2 hd (well_test_finite hsub) (1:ℂ))
        (halfLineUnitaryEvolution B q t f) =
        fullFourier (fun z => energySqrt z*(∫ x in D,F x z)) t) (t : ℝ) :
    let U := fun x => fullFourier (fun z => energySqrt z*F x z) t
    ((halfLineUnitaryEvolution B q t f : ℝ → ℂ) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] U) ∧
      ContinuousOn U (Icc (0:ℝ) 1) := by
  let G := fun (x E : ℝ) => energySqrt (E:ℂ)*F x E
  obtain ⟨hi,ct⟩ := density_observation (D:=G) hc high
  refine ⟨?_,ct t⟩
  apply well_ae_from_tests (a:=1) t _ G hi
  intro D hd hsub
  have H := tested D hd hsub t
  rw [L2.inner_indicatorConstLp_one] at H
  rw [H]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E _
  change _ = energyPhase E t * ∫ x in D,energySqrt (E:ℂ)*F x E
  rw [integral_const_mul]
  rfl

/-- Any two continuous well representatives of the same Hilbert vector
agree at every point of the closed well. -/
theorem well_representative_unique (v : HalfLineSpace) {f g : ℝ → ℂ}
    (hf : (v : ℝ→ℂ) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] f)
    (hg : (v : ℝ→ℂ) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] g)
    (cf : ContinuousOn f (Icc (0:ℝ) 1)) (cg : ContinuousOn g (Icc (0:ℝ) 1)) :
    EqOn f g (Icc (0:ℝ) 1) := by
  apply Measure.eqOn_Icc_of_ae_eq (μ:=volume) zero_ne_one _ cf cg
  rw [←restrict_Ioc_eq_restrict_Icc]
  exact hf.symm.trans hg

end ABCFormal.PaperOffset
