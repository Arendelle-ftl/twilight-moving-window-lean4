import ABCFormal.PaperOffsetBoundary
import ABCFormal.PaperOffsetEvolution
import ABCFormal.SquareGlobal
import ABCFormal.MovingGreenBox

/-! The double projection of the ordered resolvent on the compact boxed mode. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Complex Set Filter MeasureTheory Twilight Square CapWave MovingBoundary
open scoped Interval Topology

/-- Sine weight on the well before its factor √2. -/
def sineWeight (x : ℝ) : ℂ := (Real.sin (Real.pi*x):ℂ)

private theorem weight_cont : Continuous sineWeight := by unfold sineWeight; fun_prop

/-- Both integrations in the boxed scalar resolvent. The independent
logarithmic derivative m carries all sheet dependence. -/
def boxIntegral (s : ℝ) (z m : ℂ) : ℂ :=
  2 * ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1,
    sineWeight x * (well s (min x y) z * (wellD s (max x y) z + m*well s (max x y) z)) * sineWeight y

theorem boxIntegral_continuous (s : ℝ) : Continuous (fun t : ℂ × ℂ => boxIntegral s t.1 t.2) := by
  unfold boxIntegral
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  let X := fun v : ((ℂ × ℂ) × ℝ) × ℝ => v.1.2
  let Y := fun v : ((ℂ × ℂ) × ℝ) × ℝ => v.2
  let Z := fun v : ((ℂ × ℂ) × ℝ) × ℝ => v.1.1.1
  let M := fun v : ((ℂ × ℂ) × ℝ) × ℝ => v.1.1.2
  have x : Continuous X := by unfold X; fun_prop
  have y : Continuous Y := by unfold Y; fun_prop
  have z : Continuous Z := by unfold Z; fun_prop
  have m : Continuous M := by unfold M; fun_prop
  have c := well_joint s
  exact ((weight_cont.comp x).mul ((c.1.comp (z.prodMk (x.min y))).mul
    ((c.2.comp (z.prodMk (x.max y))).add (m.mul (c.1.comp (z.prodMk (x.max y))))))).mul
    (weight_cont.comp y)

private theorem regular_swap (z : ℂ) (s x y : ℝ) :
    well s (min x y) z * well s (max x y) z = well s x z * well s y z := by
  rcases le_total x y with h|h <;> simp [h,mul_comm]

set_option maxHeartbeats 1100000 in
/-- Linear dependence on the outgoing slope gives the complete square of
the mode overlap, with the factor 2 from its two normalizations. -/
theorem boxIntegral_sub (s : ℝ) (z m n : ℂ) :
    boxIntegral s z m - boxIntegral s z n = 2*(m-n)*(modeOverlap s z)^2 := by
  let d := fun m x y => sineWeight x * (well s (min x y) z *
    (wellD s (max x y) z + m*well s (max x y) z)) * sineWeight y
  let r := fun x => well s x z * sineWeight x
  have W := well_joint s
  have cw : Continuous (fun x => well s x z) := continuous_iff_continuousAt.mpr fun x => (rectangular_regular_ode s 0 z x).1.1.continuousAt
  have cn : Continuous (fun x => wellD s x z) := continuous_iff_continuousAt.mpr fun x => (rectangular_regular_ode s 0 z x).1.2.continuousAt
  have cD (m : ℂ) : Continuous (fun v : ℝ×ℝ => d m v.1 v.2) :=
    (((weight_cont.comp continuous_fst).mul ((cw.comp (continuous_fst.min continuous_snd)).mul
      ((cn.comp (continuous_fst.max continuous_snd)).add
        (continuous_const.mul (cw.comp (continuous_fst.max continuous_snd)))))).mul
      (weight_cont.comp continuous_snd))
  have cf (m : ℂ) : Continuous (fun x : ℝ => ∫ y in (0:ℝ)..1,d m x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=d m) (cD m) 0 1
  have ci (m : ℂ) (x : ℝ) : Continuous (d m x) := by
    let g : ℝ → ℝ×ℝ := fun y => (x,y)
    have hg : Continuous g := continuous_const.prodMk continuous_id
    exact Continuous.comp (g:=fun v : ℝ×ℝ => d m v.1 v.2) (f:=g) (cD m) hg
  have hsub (x y : ℝ) : d m x y - d n x y = (m-n)*r x*r y := by
    dsimp [d,r]
    linear_combination (sineWeight x*sineWeight y*(m-n))*regular_swap z s x y
  have hr : (∫ x in (0:ℝ)..1,r x)=modeOverlap s z := rfl
  change 2*(∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, d m x y) -
    2*(∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, d n x y) = _
  rw [←mul_sub,←intervalIntegral.integral_sub ((cf m).intervalIntegrable ..) ((cf n).intervalIntegrable ..)]
  have hrow (x : ℝ) : (∫ y in (0:ℝ)..1,d m x y)-(∫ y in (0:ℝ)..1,d n x y) =
      ((m-n)*modeOverlap s z)*r x := by
    rw [←intervalIntegral.integral_sub ((ci m x).intervalIntegrable ..) ((ci n x).intervalIntegrable ..)]
    simp_rw [hsub]
    rw [intervalIntegral.integral_const_mul,hr]; ring
  simp_rw [hrow]
  rw [intervalIntegral.integral_const_mul,hr]; ring

theorem outgoingSlope_jump_real {s b L : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    {E : ℝ} (hE : 0≤E) :
    outgoingSlope s b L E (Real.sqrt E) - outgoingSlope s b L E (-(Real.sqrt E:ℂ)) =
      2*I*(Real.sqrt E:ℂ)/delta s b L E := by
  have hpow : (Real.sqrt E:ℂ)^2=(E:ℂ) := by exact_mod_cast Real.sq_sqrt hE
  have hp := determinant_pair s b L hpow
  have ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (hp ▸ delta_ne_real hs hb hL hE)
  unfold outgoingSlope
  simp only [mul_neg,neg_mul,sub_neg_eq_add]
  rw [div_sub_div _ _ h₁ h₂,hp]
  congr 1
  linear_combination (2*I*(Real.sqrt E:ℂ))*exit_wronskian s b L E

/-- Boundary values of the full normalized scalar integral. -/
theorem boxed_jump_real {s b L : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    {E : ℝ} (hE : 0≤E) :
    boxIntegral s E (outgoingSlope s b L E (Real.sqrt E)) -
      boxIntegral s E (outgoingSlope s b L E (-(Real.sqrt E:ℂ))) =
      2*(Real.pi:ℂ)*I * ((Real.sqrt E:ℂ)*(2*survivalFactor s b L E)) := by
  rw [boxIntegral_sub,outgoingSlope_jump_real hs hb hL hE]
  unfold survivalFactor
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,delta_ne_real hs hb hL hE]
end ABCFormal.PaperOffset
