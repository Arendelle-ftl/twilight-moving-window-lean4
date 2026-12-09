import ABCFormal.MovingBoundaryObservation
import ABCFormal.MovingBoundaryJump
import ABCFormal.MovingUnitaryDensityL1
import ABCFormal.MovingGroundVectors

/-! Identification of both well-restricted exact Schrödinger evolutions.
The sources are actual half-line L² vectors. The proof uses the nonreal
Dirichlet resolvent, compact-energy Fourier inversion, and Fubini. -/
noncomputable section
namespace ABCFormal.MovingEvolution
open MeasureTheory Filter Set Twilight Complex MovingGreen MovingBoundary ProfileModel
open scoped Topology

/-- The physical input obtained by appending the matched decaying exterior. -/
def preparedState (B : Barrier) {f : ℝ → ℂ} (hf : Continuous f) {h : ℝ} (hh : 0<h) : HalfLineSpace :=
  (prepared_memLp B hf hh).toLp (prepared B f h)

abbrev boxedState := MovingGreen.boxedVector

abbrev cappedState := MovingGreen.capVector

theorem prepared_state_identification (B : Barrier) (q t : ℝ) {f : ℝ→ℂ} {h : ℝ}
    (hf : Continuous f) (hh : 0<h) (D : ℝ→ℝ→ℂ)
    (hD : Integrable (Function.uncurry D)
      ((volume.restrict (Ioc 0 B.a)).prod (volume.restrict (Ioi (0:ℝ)))))
    (hpos : ∀ w : ℝ→ℂ, IntegrableOn w (Ioc 0 B.a) → ∀ᵐ E : ℝ, 0<E →
       (observed B q f w h (momentum true E 0) - observed B q f w h (momentum false E 0)) /
       (2*(Real.pi:ℂ)*I) = ∫ x in Ioc 0 B.a, w x * D x E) :
    (halfLineUnitaryEvolution B q t (preparedState B hf hh) : ℝ→ℂ)
      =ᵐ[volume.restrict (Ioc 0 B.a)] fun x => ∫ E in Ioi (0:ℝ), energyPhase E t * D x E := by
  apply well_ae_from_tests _ _ _ _ hD
  intro s hs hw
  let w := s.indicator fun _ => (1:ℂ)
  have hW : IntegrableOn w (Ioc 0 B.a) := indicator_weight hs
  let P := fun v : ℝ × ℝ => observed B q f w h (momentum true v.1 v.2) -
    observed B q f w h (momentum false v.1 v.2)
  have cP : Continuous P := (observed_boundary_continuous B q hf hh hW true).sub
    (observed_boundary_continuous B q hf hh hW false)
  have hExact (E : ℝ) (j : ℕ) : scalarJump B q (preparedState B hf hh)
      (indicatorConstLp 2 hs (well_test_finite hw) (1:ℂ)) E (stoneHeight j) =
        P (E,stoneHeight j) := scalarJump_eq_observed B q E (stoneHeight_pos j) hf hh hs hw
  apply test_evolution_from_jump B q t _ hs hw (fun E => P (E,0)) _ (test_density_integrable hD hs hw)
  · filter_upwards [hpos w hW] with E hE
    by_cases hp : 0<E
    · rw [indicator_of_mem (show E ∈ Ioi (0:ℝ) from hp)]
      exact (hE hp).trans (indicator_test hs hw _)
    · rw [indicator_of_notMem (show E ∉ Ioi (0:ℝ) from hp)]
      dsimp [P]
      rw [observed_jump B q hf hW, ite_eq_left (le_of_not_gt hp)]
  · intro R
    obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn
      (cP.continuousOn (s:= Icc (-R) R ×ˢ Icc 0 1))
    refine ⟨M, Eventually.of_forall fun j E hE => ?_⟩
    rw [hExact]
    apply hM _ ⟨abs_le.mp hE, (stoneHeight_pos j).le, ?_⟩
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j] : (1:ℝ) ≤ (j:ℝ)+1)
  · intro E
    simp only [hExact]
    exact (cP.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds stoneHeight_zero))

theorem boxed_evolution_eq_green (B : Barrier) (q t : ℝ) :
    (halfLineUnitaryEvolution B q t (boxedState B) : ℝ→ℂ)
       =ᵐ[volume.restrict (Ioc 0 B.a)] fun x => B.boxedGreenEvolution q x t := by
  have H := prepared_state_identification B q t (boxInput_cont B.well_pos) (h:=1) zero_lt_one
    (fun x E => rootEnergy (E:ℂ)*B.multiplier q x E) (boxed_density_joint B q)
    (fun w hw => ae_of_all _ fun E hE => boxed_jump_density B q 1 hw hE)
  exact H.trans (ae_of_all _ fun x => (B.boxedGreenEvolution_eq q x t).symm)

theorem capped_evolution_eq_green (B : Barrier) {e h : ℝ→ℝ} {q : ℝ} (hh : 0<h q)
    (hr : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0) (t : ℝ) :
    (halfLineUnitaryEvolution B q t (cappedState B e h q hh) : ℝ→ℂ)
       =ᵐ[volume.restrict (Ioc 0 B.a)] fun x => B.capGreenEvolution e h q x t := by
  have H := prepared_state_identification B q t (capInput_cont B e h q) hh
    (fun x E => rootEnergy (E:ℂ)*B.capMultiplier e h q x E) (cap_density_joint B hh hr)
    (fun w hw => by
      have hne : ∀ᵐ E : ℝ, E ≠ e q := by simp [ae_iff]
      filter_upwards [hne] with E hE hp
      exact cap_jump_density B hw hp hE.symm hh hr)
  apply H.trans
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=0) (b:=B.a))]
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo 0 B.a) measurableSet_Ioo] with x hx
  exact (B.capGreenEvolution_eq (e:=e) (h:=h) ⟨hx.1.le,hx.2⟩ hh hr t).symm

end ABCFormal.MovingEvolution
