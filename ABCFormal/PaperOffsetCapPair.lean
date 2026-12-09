import ABCFormal.PaperOffsetCapScalar

/-! Pair the full matched resolvent with the same normalized preparation
on the entire half-line. Both exterior exponentials are integrated. -/
noncomputable section
namespace ABCFormal.PaperOffset.CapSolve
open Complex Filter Set MeasureTheory Twilight CapWave MovingGreen MovingEvolution
open scoped Topology Interval ENNReal

def family (s b L : ℝ) := DirichletFamily.fixed (potential s b L) (bounded s b L)

def vector (L a h : ℝ) (hL : 0≤L) (hh : 0<h) : HalfLineSpace :=
  ((Real.sqrt (capNormSq a h):ℂ)⁻¹) • (source_memLp hL hh a).toLp (source L a h)

private theorem source_real {L : ℝ} (hL : 0 ≤ L) (a h x : ℝ) :
    star (source L a h x) = source L a h x := by
  rw [source_eq hL]
  split_ifs
  · unfold localWave decay
    rw [← Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]
  · rw [Complex.star_def,Complex.conj_ofReal]

private theorem exterior_pair (D B : ℂ) {h : ℝ} (hh : 0 < h) (L a : ℝ)
    {p : ℂ} (hp : 0 < h+p.im) :
    (∫ y : ℝ in Ioi 0,
      (D*Complex.exp (I*p*y)+B*exitValue L a h*(Real.exp (-h*y):ℂ))*
      (exitValue L a h*(Real.exp (-h*y):ℂ))) =
      D*exitValue L a h/((h:ℂ)-I*p)+B*(exitValue L a h)^2/(2*(h:ℂ)) := by
  let c := exitValue L a h
  let f := fun y : ℝ => (D*Complex.exp (I*p*y))*(c*(Real.exp (-h*y):ℂ))
  let g := fun y : ℝ => B*c^2*(Real.exp (-(2*h)*y):ℂ)
  have eqf (y : ℝ) : f y = D*c*Complex.exp ((I*p-(h:ℂ))*y) := by
    have t : (I*p-(h:ℂ))*(y:ℂ)=I*p*y+((-h*y:ℝ):ℂ) := by push_cast; ring
    rw [t,Complex.exp_add,← Complex.ofReal_exp]
    unfold f; ring
  have hi : IntegrableOn f (Ioi 0) := by
    have hh' : (I*p-(h:ℂ)).re < 0 := by simp; linarith
    exact ((integrableOn_exp_mul_complex_Ioi hh' 0).const_mul (D*c)).congr
      (Eventually.of_forall fun y => (eqf y).symm)
  have hneg : -(2*h)<0 := by linarith
  have gi : IntegrableOn g (Ioi 0) :=
    (integrableOn_exp_mul_Ioi hneg 0).ofReal.const_mul _
  have H : (fun y : ℝ => (D*Complex.exp (I*p*y)+B*c*(Real.exp (-h*y):ℂ))*
      (c*(Real.exp (-h*y):ℂ))) = fun y => f y+g y := by
    funext y
    have e : -(2*h)*y=(-h*y)+(-h*y) := by ring
    simp only [f,g,e,Real.exp_add,Complex.ofReal_mul]; ring
  change (∫ y : ℝ in Ioi 0, (D*Complex.exp (I*p*y)+B*c*(Real.exp (-h*y):ℂ))*
      (c*(Real.exp (-h*y):ℂ))) = _
  rw [H,integral_add hi gi]
  have h1 := exteriorIntegral_eq D p L a h hp
  have F : (∫ y : ℝ in Ioi 0, f y)=D*c/((h:ℂ)-I*p) := by
    simpa [f,c,exitValue,Complex.ofReal_mul,neg_mul] using h1
  rw [F]
  dsimp only [g]
  rw [integral_const_mul, integral_complex_ofReal,integral_exp_mul_Ioi hneg]
  simp [c]
  ring

private theorem transform_integral {s b L a h : ℝ} (hL : 0<L) (hh : 0<h)
    {p : ℂ} (hp : 0 < h+p.im)
    (integ : IntegrableOn (fun x => value s b L a h p x * source L a h x) (Ioi 0)) :
    (∫ x : ℝ in Ioi 0, value s b L a h p x * source L a h x) /
      (Real.sqrt (capNormSq a h):ℂ)^2 = scalar s b L a h p := by
  let f := fun x => value s b L a h p x * source L a h x
  let r := 1+L
  have hr : 0≤r := by dsimp [r]; linarith
  let z := p^2
  let a0 := A (E s a) z
  let b0 := B h z
  let c := C s b L a h p
  let d := D s b L a h p
  let w := fun x : ℝ => (Real.sin (a*x):ℂ)
  let y := fun x : ℝ => ((Real.sin a*Real.exp (-(h*x)):ℝ):ℂ)
  let g₁ := fun x : ℝ => a0*(w x)^2+c*(Square.well s x z*w x)
  let g₂ := fun x : ℝ => a0*(y x)^2+c*(Square.U s b x z*y x)
  have splitF : (∫ x in Ioi (0:ℝ), f x) = (∫ x in (0:ℝ)..1,f x) +
      (∫ x in (1:ℝ)..r,f x) + ∫ x in Ioi r,f x := by
    have h1 : IntervalIntegrable f volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (integ.mono_set Ioc_subset_Ioi_self)
    have h2 : IntervalIntegrable f volume 1 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by dsimp [r]; linarith)).mpr
        (integ.mono_set (fun x hx => zero_lt_one.trans hx.1))
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,intervalIntegral.integral_of_le hr,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (integ.mono_set Ioc_subset_Ioi_self)
        (integ.mono_set (Ioi_subset_Ioi hr)),Ioc_union_Ioi_eq_Ioi hr]
  have wellI : (∫ x in (0:ℝ)..1,f x)=∫ x in (0:ℝ)..1,g₁ x := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x : ℝ ∂volume, x≠1 := by simp [ae_iff]
    filter_upwards [hne] with x hn hx
    rw [uIoc_of_le zero_le_one] at hx
    have xl := lt_of_le_of_ne hx.2 hn
    have xr : x<1+L := by linarith
    simp only [f,value,ite_eq_right (not_le.mpr xr),ite_eq_right (not_le.mpr xl),
      source_eq hL.le,g₁,w,z,a0,c]
    ring
  have barI : (∫ x in (1:ℝ)..r,f x)=∫ x in (0:ℝ)..L,g₂ x := by
    have sh := intervalIntegral.integral_comp_add_right (a:=0) (b:=L) f 1
    rw [zero_add,add_comm L 1] at sh
    rw [←sh]
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x : ℝ ∂volume, x≠L := by simp [ae_iff]
    filter_upwards [hne] with x hn hx
    rw [uIoc_of_le hL.le] at hx
    have xl := lt_of_le_of_ne hx.2 hn
    have xr : x+1<1+L := by linarith
    have x1 : 1≤x+1 := by linarith [hx.1]
    simp only [f,value,ite_eq_right (not_le.mpr xr),ite_eq_left x1,source_eq hL.le,
      localWave,decay,add_sub_cancel_right,g₂,y,z,a0,c,Complex.ofReal_mul,neg_mul]
    ring
  have extI : (∫ x in Ioi r, f x) =
      d*exitValue L a h/((h:ℂ)-I*p)+b0*exitValue L a h^2/(2*(h:ℂ)) := by
    have sh := (measurePreserving_add_right volume r).setIntegral_preimage_emb
      (Homeomorph.addRight r).measurableEmbedding f (Ioi r)
    have T : (fun x : ℝ => x+r) ⁻¹' Ioi r = Ioi 0 := by ext x; simp
    rw [T] at sh
    rw [←sh,←exterior_pair d b0 hh L a hp]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have xr : 1+L≤x+r := by dsimp [r]; linarith [show 0<x from hx]
    simp [f,value,source,ProfileTransfer.join,incident,decay,xr,r,d,b0,z,neg_mul]
  have cw : Continuous w := by dsimp [w]; fun_prop
  have cy : Continuous y := by dsimp [y]; fun_prop
  have hw : Continuous (fun x => Square.well s x z) := continuous_iff_continuousAt.mpr
    fun x => (rectangular_regular_ode s b z x).1.1.continuousAt
  have hu : Continuous (fun x => Square.U s b x z) := continuous_iff_continuousAt.mpr
    fun x => (rectangular_regular_ode s b z x).2.1.continuousAt
  have g1 := intervalIntegral.integral_add (((continuous_const (y:=a0)).mul (cw.pow 2)).intervalIntegrable (μ:=volume) 0 1)
    (((continuous_const (y:=c)).mul (hw.mul cw)).intervalIntegrable (μ:=volume) 0 1)
  have g2 := intervalIntegral.integral_add (((continuous_const (y:=a0)).mul (cy.pow 2)).intervalIntegrable (μ:=volume) 0 L)
    (((continuous_const (y:=c)).mul (hu.mul cy)).intervalIntegrable (μ:=volume) 0 L)
  simp only [Pi.mul_apply,Pi.pow_apply] at g1 g2
  change (∫ x in Ioi (0:ℝ),f x)/_ = _
  rw [splitF,wellI,barI,extI]
  dsimp only [g₁,g₂]
  rw [g1,g2]
  simp only [intervalIntegral.integral_const_mul,scalar,finiteMass,capFinite,w,y,z,a0,b0,c,d]
  ring

/-- Full normalized self-pairing of the physical resolvent. -/
theorem physical_scalar {s b L a h : ℝ} (hL : 0<L) (hh : 0<h)
    (hdisp : b^2-h^2=a^2+s^2) (hmatch : a*Real.cos a = -h*Real.sin a)
    {p : ℂ} (hp : 0<p.im) (hz : (p^2).im ≠ 0)
    (hf : Square.V s b L (p^2)-I*p*Square.U s b L (p^2)≠0) :
    let f := vector L a h hL.le hh
    @inner ℂ HalfLineSpace _ f (halfLineResolvent (family s b L) 0 (p^2) hz f)=scalar s b L a h p := by
  let f := (source_memLp hL.le hh a).toLp (source L a h)
  let R := halfLineResolvent (family s b L) 0 (p^2) hz
  let N := (Real.sqrt (capNormSq a h):ℂ)
  have hF := (source_memLp hL.le hh a).coeFn_toLp
  have H := actual_resolvent hL hh hdisp hmatch hp hz hf
  have eq : (fun x => @inner ℂ ℂ _ (f x) ((R f) x)) =ᵐ[halfLineMeasure]
      (fun x => value s b L a h p x * source L a h x) := by
    filter_upwards [hF,H] with x hF hR
    change f x=source L a h x at hF
    change (R f) x=value s b L a h p x at hR
    rw [hF,hR,RCLike.inner_apply']
    change star (source L a h x)*_= _
    rw [source_real hL.le,mul_comm]
  have hi := (L2.integrable_inner (𝕜:=ℂ) f (R f)).congr eq
  have integral := transform_integral hL hh (add_pos hh hp) hi
  have intEq : @inner ℂ HalfLineSpace _ f (R f) = ∫ x in Ioi (0:ℝ), value s b L a h p x*source L a h x := by
    rw [L2.inner_def]; exact integral_congr_ae eq
  rw [←intEq] at integral
  change @inner ℂ HalfLineSpace _ (N⁻¹ • f) (R (N⁻¹ • f))=_
  rw [map_smul,inner_smul_left,inner_smul_right,←integral]
  have hn : (starRingEnd ℂ) N=N := Complex.conj_ofReal _
  rw [map_inv₀,hn]
  ring

end ABCFormal.PaperOffset.CapSolve
