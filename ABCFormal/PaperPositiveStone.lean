import ABCFormal.PaperDirichletFamily
import ABCFormal.SquareGlobal

/-! A regular continuum density with an integrable high-energy tail gives
the positive-ray Fourier formula for the actual Dirichlet evolution. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Complex Filter Set MeasureTheory Twilight MovingEvolution
open scoped Topology Interval

private theorem sqrt_cast {E : ℝ} (he : 0≤E) : energySqrt (E:ℂ)=(Real.sqrt E:ℂ) := by
  rw [energySqrt,Real.sqrt_eq_rpow,Complex.ofReal_cpow he]
  push_cast; rfl

theorem positive_stone_fourier (B : DirichletFamily) (q : ℝ)
    (hpos : ∀ u : (closedHalfLineHamiltonian B q).domain,
      0≤(@inner ℂ HalfLineSpace _ (u:HalfLineSpace) (closedHalfLineHamiltonian B q u)).re)
    (f g : HalfLineSpace) {F : ℂ → ℂ}
    (ha : ∀ E : ℝ, 0≤E → ContinuousAt F (E:ℂ))
    (high : ∃ R C : ℝ, 1≤R ∧ 0≤C ∧ ∀ E : ℝ, R≤E → ‖energySqrt (E:ℂ)*F E‖ ≤ C/E^2)
    (lim : ∀ E : ℝ, 0≤E → Tendsto (fun v : ℕ×ℝ => scalarJump B q f g v.2 (stoneHeight v.1))
      (atTop ×ˢ 𝓝 E) (𝓝 (2*(Real.pi:ℂ)*I*((Real.sqrt E:ℂ)*F E)))) (t : ℝ) :
    @inner ℂ _ _ g (halfLineUnitaryEvolution B q t f) =
      fullFourier (fun z => energySqrt z*F z) t := by
  let d := fun x : ℝ => (Real.sqrt x:ℂ)*F x
  let c := 2*(Real.pi:ℂ)*I
  have cz : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have zd (x : ℝ) (hx : x≤0) : d x=0 := by simp [d,Real.sqrt_eq_zero_of_nonpos hx]
  have cd : Continuous d := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : 0≤x
    · exact ((continuous_ofReal.comp Real.continuous_sqrt).continuousAt).mul
        ((ha x hx).comp continuous_ofReal.continuousAt)
    · apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (lt_of_not_ge hx)] with y hy
      exact (zd y hy.le)
  obtain ⟨R,C,hR,_,hC⟩ := high
  have hRp := zero_lt_one.trans_le hR
  have hdneg : IntegrableOn d (Iic 0) := (integrableOn_zero).congr_fun (fun x hx => (zd x hx).symm) measurableSet_Iic
  have hdcomp : IntegrableOn d (Ioc 0 R) := cd.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdinf : IntegrableOn d (Ioi R) := by
    apply ((integrableOn_Ioi_rpow_of_lt (a:= -(2:ℝ)) (by norm_num) hRp).const_mul C).mono'
      cd.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi R) measurableSet_Ioi] with x hx
    have hp := (hRp.trans hx).le
    have h := hC x hx.le
    rw [sqrt_cast hp] at h
    simpa [d,Real.rpow_neg hp,Real.rpow_two,div_eq_mul_inv] using h
  have hposI : IntegrableOn d (Ioi 0) := by
    simpa only [Ioc_union_Ioi_eq_Ioi hRp.le] using hdcomp.union hdinf
  have hi : Integrable d := by simpa only [Iic_union_Ioi,integrableOn_univ] using hdneg.union hposI
  have H := PaperDirichletFamily.positive_stone B q hpos f g (continuous_const.mul cd)
    (hi.const_mul c) (fun x hx => by simp [zd x hx.le]) lim t
  rw [H,fullFourier]
  have same : (fun E : ℝ => exp (-I*(E:ℂ)*t)*(c*d E)) =
      fun E : ℝ => c*((Ioi (0:ℝ)).indicator (fun x => exp (-I*(x:ℂ)*t)*(energySqrt (x:ℂ)*F x)) E) := by
    funext E
    by_cases he : 0<E
    · rw [indicator_of_mem (show E∈Ioi (0:ℝ) from he),sqrt_cast he.le]
      dsimp [d]; ring
    · simp [zd E (le_of_not_gt he),indicator_of_notMem (show E∉Ioi (0:ℝ) from he)]
  change 1/c * (∫ E : ℝ, exp (-I*(E:ℂ)*t)*(c*d E)) = _
  rw [same,integral_const_mul,integral_indicator measurableSet_Ioi,one_div,← mul_assoc]
  change c⁻¹*c*_ = _
  rw [inv_mul_cancel₀ cz,one_mul]

end ABCFormal.PaperOffset
