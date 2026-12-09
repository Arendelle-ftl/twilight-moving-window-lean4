import ABCFormal.PaperOffsetCapBoundary
import ABCFormal.MovingUnitaryObservation

/-! Compact well detectors applied to the genuine cap resolvent. -/
noncomputable section
namespace ABCFormal.PaperOffset.CapSolve
open Set Filter MeasureTheory Complex Twilight CapWave Square MovingEvolution MovingBoundary
open scoped Topology Interval ENNReal ComplexConjugate

/-- The normalized forced solution inside the unit well. -/
def wellValue (s b L a h : ℝ) (p : ℂ) (x : ℝ) : ℂ :=
  (A (E s a) (p^2)*(Real.sin (a*x):ℂ)+C s b L a h p*well s x (p^2)) /
    (Real.sqrt (capNormSq a h):ℂ)

/-- Every measurable subset of the well probes the explicit physical
resolvent by a finite spatial integral. -/
theorem tested_resolvent {s b L a h : ℝ} (hL : 0<L) (hh : 0<h)
    (disp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a)
    {S : Set ℝ} (hS : MeasurableSet S) (sub : S ⊆ Ioc 0 1)
    {p : ℂ} (hp : 0<p.im) (hz : (p^2).im≠0) :
    let f := vector L a h hL.le hh
    @inner ℂ HalfLineSpace _ (indicatorConstLp 2 hS (well_test_finite sub) (1:ℂ))
      (halfLineResolvent (family s b L) 0 (p^2) hz f) =
      ∫ x in S, wellValue s b L a h p x := by
  let f₀ := (source_memLp hL.le hh a).toLp (source L a h)
  let N := (Real.sqrt (capNormSq a h):ℂ)
  let R := halfLineResolvent (family s b L) 0 (p^2) hz
  have nz : p≠0 := fun e => by simp [e] at hp
  have H := actual_resolvent hL hh disp hm hp hz
    (PaperOffsetColumns.physical_wall_nonzero s b L hL nz hp.le)
  have ne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
  dsimp only
  rw [L2.inner_indicatorConstLp_one,←test_restrict hS sub]
  apply integral_congr_ae
  have ne' : ∀ᵐ x : ℝ ∂halfLineMeasure.restrict S, x ≠ 1 := by
    rw [test_restrict hS sub]; exact ae_restrict_of_ae ne1
  filter_upwards [ae_restrict_of_ae (s:=S) H,
    ae_restrict_of_ae (s:=S) (Lp.coeFn_smul N⁻¹ (R f₀)),
    ae_restrict_mem (μ:=halfLineMeasure) hS,ne'] with x hr hs hx hn
  have x1 := lt_of_le_of_ne (sub hx).2 hn
  change (R f₀) x=value s b L a h p x at hr
  change (R (N⁻¹ • f₀)) x = _
  rw [map_smul,hs,Pi.smul_apply,smul_eq_mul,hr]
  simp only [value,ite_eq_right (show ¬1+L≤x by linarith),ite_eq_right (not_le.mpr x1),wellValue,N,div_eq_mul_inv]
  ring

theorem tested_nonreal_jump {s b L a h : ℝ} (hL : 0<L) (hh : 0<h)
    (disp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a)
    {S : Set ℝ} (hS : MeasurableSet S) (sub : S ⊆ Ioc 0 1)
    (w η : ℝ) (hη : 0<η) :
    let f := vector L a h hL.le hh
    let M := fun p : ℂ => ∫ x in S, wellValue s b L a h p x
    scalarJump (family s b L) 0 f (indicatorConstLp 2 hS (well_test_finite sub) (1:ℂ))
      w η = M (momentum true w η)-M (momentum false w η) := by
  let f := vector L a h hL.le hh
  let M := fun p : ℂ => ∫ x in S, wellValue s b L a h p x
  let g := indicatorConstLp 2 hS (well_test_finite sub) (1:ℂ)
  have sheet (upper : Bool) : @inner ℂ HalfLineSpace _ g (totalHalfLineResolvent (family s b L) 0
      (energyPoint w (if upper then η else -η)) f)=M (momentum upper w η) := by
    have sq := momentum_sq upper w hη.le
    have hn : (momentum upper w η ^ 2).im≠0 := by
      rw [sq]
      cases upper <;> simp [energyPoint,hη.ne']
    rw [←sq,totalHalfLineResolvent_of_nonreal _ _ _ hn]
    exact tested_resolvent hL hh disp hm hS sub (momentum_im_pos upper w hη) hn
  dsimp only
  unfold scalarJump actualResolventJump
  rw [sub_apply,inner_sub_right]
  simpa only [f,g,M,Bool.false_eq_true,ite_false,ite_true,energyPoint,ofReal_neg,neg_mul,←sub_eq_add_neg]
    using congrArg₂ (·-·) (sheet true) (sheet false)

/-- On the real momentum axis away from the removable preparation energy,
the two well solutions have exactly the normalized rank-one jump. -/
theorem wellValue_jump {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L) (hh : 0<h)
    (disp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a)
    (r x : ℝ) (he : E s a-(r:ℂ)^2≠0) :
    wellValue s b L a h r x-wellValue s b L a h (-(r:ℂ)) x =
    2*(Real.pi:ℂ)*I*r*capPointFactor s b L x a h ((r:ℂ)^2) := by
  let z := (r:ℂ)^2
  let c := exitValue L a h
  let u := U s b L z
  let v := V s b L z
  let e := E s a
  have hd : delta s b L z≠0 := by
    dsimp only [z]
    rw [←Complex.ofReal_pow]
    exact delta_ne_real hs hb hL (sq_nonneg r)
  have det : (v-I*r*u)*(v+I*r*u)=delta s b L z := determinant_pair _ _ _ rfl
  have nw := mul_ne_zero_iff.mp (det ▸ hd)
  have nh : (h:ℂ)^2+z≠0 := by
    dsimp only [z]
    rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have H := capSpectrum_identity (L:=L) hh disp hm z nh
  change (e-z)*((h:ℂ)^2+z)*capSpectrum s b L a h z=(b:ℂ)^2*c*((h:ℂ)*u+v) at H
  have bh : (b:ℂ)^2-(h:ℂ)^2=e := by dsimp [e,E]; exact_mod_cast disp
  have hA : A e z-B h z=(b:ℂ)^2/((e-z)*((h:ℂ)^2+z)) := by
    dsimp [A,B]
    have ne : e-z≠0 := he
    rw [sub_neg_eq_add,←one_div,←one_div,div_add_div _ _ ne nh]
    congr 1; linear_combination -bh
  have spectrum : (A e z-B h z)*c*((h:ℂ)*u+v)=capSpectrum s b L a h z := by
    rw [hA,div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_eq_iff (mul_ne_zero he nh)).mpr
    linear_combination -H
  have dc : C s b L a h r-C s b L a h (-(r:ℂ)) =
      2*I*r*capSpectrum s b L a h z/delta s b L z := by
    simp only [C,neg_sq,mul_neg,neg_mul,←sub_eq_add_neg,sub_neg_eq_add]
    change ((h:ℂ)+I*r)*(A e z-B h z)*c/(v-I*r*u)-
      ((h:ℂ)-I*r)*(A e z-B h z)*c/(v+I*r*u)=_
    rw [←spectrum,←det]
    field_simp [nw.1,nw.2]; ring
  let N := (Real.sqrt (capNormSq a h):ℂ)
  have eq : wellValue s b L a h r x-wellValue s b L a h (-(r:ℂ)) x =
      (C s b L a h r-C s b L a h (-(r:ℂ)))*well s x z/N := by simp only [wellValue,neg_sq,z,N]; ring
  rw [eq,dc]
  unfold capPointFactor
  change 2*I*(r:ℂ)*capSpectrum s b L a h z/delta s b L z*well s x z/N =
    2*(Real.pi:ℂ)*I*(r:ℂ)*(well s x z*capSpectrum s b L a h z/((Real.pi:ℂ)*delta s b L z*N))
  by_cases n0 : N=0
  · simp [n0]
  have pi0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [n0,hd,pi0]

end ABCFormal.PaperOffset.CapSolve
