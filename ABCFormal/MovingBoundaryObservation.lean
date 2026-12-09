import ABCFormal.MovingBoundaryKernel
import ABCFormal.MovingGreenMatched
import ABCFormal.MovingUnitaryObservation

/-! The nonreal resolvent jump seen by an arbitrary measurable subset of
the well equals the difference of the continuous ordered Green boundary
families. This identifies the quantities in local Stone inversion. -/
noncomputable section
namespace ABCFormal.MovingBoundary
open Set Filter MeasureTheory Complex MovingEvolution MovingGreen ProfileModel
open Twilight (HalfLineSpace halfLineMeasure)
open scoped Topology

theorem indicator_test {a : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hw : s ⊆ Ioc 0 a) (G : ℝ → ℂ) :
    (∫ x in Ioc 0 a, s.indicator (fun _ => (1:ℂ)) x * G x) = ∫ x in s, G x := by
  simp_rw [← Set.indicator_mul_left, one_mul]
  rw [setIntegral_indicator hs,inter_eq_right.mpr hw]

theorem indicator_weight {a : ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    IntegrableOn (s.indicator (fun _ => (1:ℂ))) (Ioc 0 a) :=
  (integrable_const (μ:=volume.restrict (Ioc 0 a)) (c:=(1:ℂ))).indicator hs

/-- The spatial representative of the genuine resolvent already gives this
nonreal matrix element, for every admissible continuous prepared source. -/
theorem observed_resolvent (B : Barrier) (q : ℝ) {p : ℂ} (hp : 0<p.im) (hz : (p^2).im≠0)
    {f : ℝ→ℂ} (hf : Continuous f) {h : ℝ} (hh : 0<h) {s : Set ℝ}
    (hs : MeasurableSet s) (hw : s ⊆ Ioc 0 B.a) :
    let ψ := (prepared_memLp B hf hh).toLp (prepared B f h)
    @inner ℂ HalfLineSpace _ (indicatorConstLp 2 hs (well_test_finite hw) (1:ℂ))
      (totalHalfLineResolvent B q (p^2) ψ) = observed B q f (s.indicator (fun _ => (1:ℂ))) h p := by
  have hF : ProfileCapGreen.wall (B.regular q) (B.a+B.d) p≠0 := by
    rw [B.full_wall]; exact B.jost_physical_ne_zero q hp.le
  have H := resolvent_inside B q hp hz hF hf hh
  dsimp only
  rw [L2.inner_indicatorConstLp_one,observed,indicator_test hs hw,totalHalfLineResolvent_of_nonreal B q _ hz,
    ←test_restrict hs hw]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s:=s) H,ae_restrict_mem (μ:=halfLineMeasure) hs] with x hx hxS
  exact hx (lt_of_le_of_lt (hw hxS).2 (lt_add_of_pos_right B.a B.width_pos))

theorem scalarJump_eq_observed (B : Barrier) (q E : ℝ) {η : ℝ} (hη : 0<η)
    {f : ℝ→ℂ} (hf : Continuous f) {h : ℝ} (hh : 0<h) {s : Set ℝ}
    (hs : MeasurableSet s) (hw : s ⊆ Ioc 0 B.a) :
    let ψ := (prepared_memLp B hf hh).toLp (prepared B f h)
    let w := s.indicator (fun _ => (1:ℂ))
    scalarJump B q ψ (indicatorConstLp 2 hs (well_test_finite hw) (1:ℂ)) E η =
      observed B q f w h (momentum true E η) - observed B q f w h (momentum false E η) := by
  have hi (b : Bool) : ((momentum b E η)^2).im ≠ 0 := by
    rw [momentum_sq b E hη.le]; cases b <;> simp [energyPoint,hη.ne']
  have hplus := observed_resolvent B q (momentum_im_pos true E hη) (hi true) hf hh hs hw
  have hminus := observed_resolvent B q (momentum_im_pos false E hη) (hi false) hf hh hs hw
  simp only [momentum_sq _ E hη.le,energyPoint,ite_true,Bool.false_eq_true,ite_false,ofReal_neg,neg_mul,
    ← sub_eq_add_neg] at hplus hminus
  have sub_apply (A D : HalfLineSpace →L[ℂ] HalfLineSpace) (v : HalfLineSpace) :
      (A - D) v = A v - D v := rfl
  dsimp only [scalarJump,actualResolventJump]
  rw [sub_apply,inner_sub_right,hplus,hminus]

end ABCFormal.MovingBoundary
