import ABCFormal.PoschlPhysical

/-! Scalar survival with the normalized capped state as both source and
detector. The integrals at both ends extend over the entire half-line. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace ABCFormal.PoschlSeries
open ABCFormal.PoschlTeller

def survivalZeroDensity (q B : ℝ) (ψ : ℝ → ℝ) : ℂ :=
  ∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ), (ψ x:ℂ)*densityFactor (q^2) B x y 0*(ψ y:ℂ)

def survivalPole (q c : ℝ) (p : ℂ) (ψ : ℝ → ℝ) : ℂ :=
  ∫ x in Ioi (0:ℝ), (ψ x:ℂ)*cappedPoleVector q c p ψ x

theorem survivalZeroDensity_factor (q B : ℝ) (ψ : ℝ → ℝ) :
    survivalZeroDensity q B ψ = (capOverlap q B ψ:ℂ)^2/(rightJost (q^2) B 0 0)^2 := by
  let u := fun x => (regularValue (q^2) B 0 x).re*ψ x
  let d := (rightJost (q^2) B 0 0)^2
  have h (x y : ℝ) : (ψ x:ℂ)*densityFactor (q^2) B x y 0*(ψ y:ℂ) =
      ((u x:ℂ)/d)*(u y:ℂ) := by
    simp only [u,d,Complex.ofReal_mul,regularValue_zero_isReal,densityFactor,neg_zero]
    ring
  simp only [survivalZeroDensity,h,integral_const_mul,integral_complex_ofReal]
  change (∫ x in Ioi (0:ℝ), ((u x:ℂ)/d)*(capOverlap q B ψ:ℂ)) = _
  rw [integral_mul_const,integral_div,integral_complex_ofReal]
  change (capOverlap q B ψ:ℂ)/d*(capOverlap q B ψ:ℂ) = _
  ring

theorem survivalPole_factor (q c : ℝ) (p : ℂ) (ψ : ℝ → ℝ) :
    survivalPole q c p ψ = poleFactor (q^2) (log (c*q)) p*(fullPoleCoupling q c p ψ)^2 := by
  let B := log (c*q)
  let A := poleFactor (q^2) B p*fullPoleCoupling q c p ψ
  have h (x : ℝ) : (ψ x:ℂ)*cappedPoleVector q c p ψ x =
      A*(pairRegular (q^2) B p x*(ψ x:ℂ)) := by unfold cappedPoleVector A B; ring
  simp only [survivalPole,h,integral_const_mul]
  change (poleFactor (q^2) B p*fullPoleCoupling q c p ψ)*fullPoleCoupling q c p ψ = _
  ring

theorem survival_cut_action {c E : ℝ} {eig : ℝ → ℝ} {ψ dψ : ℝ → ℝ → ℝ}
    (hc : 0<c) (hE : 0≤E)
    (hprep : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q)) :
    Tendsto (fun q : ℝ => log (innerCutConstant*‖survivalZeroDensity q (log (c*q)) (ψ q)‖)/(π*q))
      atTop (𝓝 (-2)) ∧ ∀ᶠ q : ℝ in atTop, 0 < innerCutConstant*‖survivalZeroDensity q (log (c*q)) (ψ q)‖ := by
  have hB := Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hs : Tendsto (fun q : ℝ => π*q) atTop atTop := tendsto_id.const_mul_atTop pi_pos
  have hK : 0 < innerCutConstant := by unfold innerCutConstant; positivity
  have hO : ∀ᶠ q : ℝ in atTop, 0 < capOverlap q (log (c*q)) (ψ q) := by
    filter_upwards [hprep,eventually_ge_atTop (max 4 (E+4)),hB.eventually_ge_atTop (preparationRadius c E)] with q hq hq' hb
    exact lt_of_lt_of_le (by positivity) (capped_overlap_bounds hc hq' hb hq).2.1
  have hcollapse (q : ℝ) (h : 0 < capOverlap q (log (c*q)) (ψ q)) :
      ‖survivalZeroDensity q (log (c*q)) (ψ q)‖ =
      (capOverlap q (log (c*q)) (ψ q))^2/(realProfile (q^2) (wallArgument (log (c*q)) 0))^2 := by
    rw [survivalZeroDensity_factor,show rightJost (q^2) (log (c*q)) 0 0 =
      (realProfile (q^2) (wallArgument (log (c*q)) 0):ℂ) by simp [rightJost,profile_zero_eq],
      norm_div,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos h,abs_of_pos (realProfile_pos (sq_nonneg q) _)]
  have hC := (tendsto_const_nhds (x:=log innerCutConstant)).div_atTop hs
  have hh := (hC.add ((capped_overlap_log_cost hc hE hprep).const_mul 2)).sub ((cavity_wall_log_limit hc).const_mul 2)
  norm_num at hh
  constructor
  · apply hh.congr'
    filter_upwards [hO] with q ho
    have hf := realProfile_pos (sq_nonneg q) (log (c*q))
    rw [hcollapse q ho,Real.log_mul hK.ne' (div_pos (sq_pos_of_pos ho) (sq_pos_of_pos hf)).ne',
      Real.log_div (sq_pos_of_pos ho).ne' (sq_pos_of_pos hf).ne',Real.log_pow,Real.log_pow]
    ring
  · filter_upwards [hO] with q ho
    rw [hcollapse q ho]
    exact mul_pos hK (div_pos (sq_pos_of_pos ho) (sq_pos_of_pos (realProfile_pos (sq_nonneg q) _)))

/-- Scalar survival of the same entire capped state at both ends. On its
physical first branch the envelope crossing is ten actions. -/
theorem capped_first_mode_survival {c E p₀ : ℝ} {eig : ℝ → ℝ} {p : ℝ → ℂ} {ψ dψ : ℝ → ℝ → ℝ}
    (hc : 0<c) (hE : 0≤E) (hp₀ : 0<p₀) (hp₁ : p₀<1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (log (c*q)) (p q) 0 = 0)
    (hprep : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q))
    (hground : ∀ u v, ABCFormal.DirichletZeroSolution (fun x => liouvillePotential c x-p₀^2) u v →
      ∀ x, 0<x → 0<u x) :
    Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData ‖survivalPole q c (p q) (ψ q)‖
      (innerCutConstant*‖survivalZeroDensity q (log (c*q)) (ψ q)‖) (-2*((p q)^2).im))/(π*q)) atTop (𝓝 10) := by
  obtain ⟨m,M,hm,hC⟩ := capped_first_mode_coupling hc hE hp₀ hp₁ hlim hprep hground
  obtain ⟨hf,hfp⟩ := cavity_pole_factor_action hc hp₀ hp₁ hlim hzero
  obtain ⟨hd,hdp⟩ := survival_cut_action hc hE hprep
  have ha := hf.add ((log_squeeze hm hC).const_mul 2)
  norm_num at ha
  have hr := ha.sub hd
  norm_num at hr
  apply (Action.coefficient_ten_iff (tendsto_id.const_mul_atTop pi_pos) (cavity_pole_width_action hc hp₀ hp₁ hlim hzero)).2
  apply hr.congr'
  filter_upwards [hfp,hC,hdp] with q hF hI hD
  have hF' := norm_pos_iff.mpr hF.1
  have hI' := hm.trans_le hI.1
  rw [survivalPole_factor,norm_mul,norm_pow,
    Real.log_div (mul_pos hF' (sq_pos_of_pos hI')).ne' hD.ne',
    Real.log_mul hF'.ne' (sq_pos_of_pos hI').ne',Real.log_pow]
  simp only [id_eq]
  ring

end ABCFormal.PoschlSeries
