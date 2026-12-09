import ABCFormal.PaperOffsetSupplement
import ABCFormal.MovingGreenMatched
import ABCFormal.PaperDirichletFamily

/-! Resolvent of the offset rectangle on the complete capped source. The two
particular solutions and the two homogeneous corrections are matched at the
exit. Everything is written in energy measured above the exterior floor. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Complex Filter Set MeasureTheory Twilight CapWave MovingGreen
open scoped Topology Interval ENNReal
namespace CapSolve

def E (s a : ℝ) : ℂ := ((a^2+s^2:ℝ):ℂ)
def exitValue (L a h : ℝ) : ℂ := ((Real.sin a*Real.exp (-(h*L)):ℝ):ℂ)
def A (e z : ℂ) := (e-z)⁻¹
def B (h : ℝ) (z : ℂ) := -((h:ℂ)^2+z)⁻¹
def C (s b L a h : ℝ) (p : ℂ) :=
  ((h:ℂ)+I*p)*(A (E s a) (p^2)-B h (p^2))*exitValue L a h/
    (Square.V s b L (p^2)-I*p*Square.U s b L (p^2))
def D (s b L a h : ℝ) (p : ℂ) :=
  C s b L a h p*Square.U s b L (p^2)+(A (E s a) (p^2)-B h (p^2))*exitValue L a h

def potential (s b L : ℝ) :=
  ProfileTransfer.join (1+L) (ProfileTransfer.join 1 (fun _ => s^2) (fun _ => b^2)) (fun _ => 0)

def localWave (a h : ℝ) (x : ℝ) : ℂ := (Real.sin a:ℂ)*decay h 1 x

def source (L a h : ℝ) :=
  ProfileTransfer.join (1+L)
    (ProfileTransfer.join 1 (fun x => (Real.sin (a*x):ℂ)) (localWave a h))
    (fun x => exitValue L a h*decay h (1+L) x)

private theorem regular_zero (s : ℝ) (z : ℂ) : Square.well s 0 z=0 ∧ Square.wellD s 0 z=1 := by
  rw [Square.well,Square.wellD,energyBarrierSine_eq _ (energySqrt_sq _),
    energyBarrierCosine_eq _ (energySqrt_sq _)]
  simp [sinhOverK]

private theorem well_ode (s : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun y => Square.well s y z) (Square.wellD s x z) x ∧
    HasDerivAt (fun y => Square.wellD s y z) ((((s:ℂ)^2)-z)*Square.well s x z) x :=
  (rectangular_regular_ode s 0 z x).1

private theorem forced_sum {W : ℝ} {z e A C : ℂ} {y v r d : ℝ→ℂ}
    (hy : ∀ x, HasDerivAt y (v x) x ∧ HasDerivAt v (((W:ℂ)-e)*y x) x)
    (hr : ∀ x, HasDerivAt r (d x) x ∧ HasDerivAt d (((W:ℂ)-z)*r x) x)
    (ha : A*(e-z)=1) :
    ∃ u : Forced (fun _ => W) z y,
      u.y=(fun x => A*y x+C*r x) ∧ u.v=(fun x => A*v x+C*d x) := by
  let f := fun x => A*y x+C*r x
  let df := fun x => A*v x+C*d x
  have h1 (x : ℝ) : HasDerivAt f (df x) x := ((hy x).1.const_mul A).add ((hr x).1.const_mul C)
  have h2 (x : ℝ) : HasDerivAt df (((W:ℂ)-z)*f x-y x) x := by
    apply (((hy x).2.const_mul A).add ((hr x).2.const_mul C)).congr_deriv
    dsimp [f]
    linear_combination -(y x)*ha
  exact ⟨⟨f,df,continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt,
    continuous_iff_continuousAt.mpr fun x => (h2 x).continuousAt,
    fun x _ => (h1 x).hasDerivWithinAt,fun x _ => (h2 x).hasDerivWithinAt⟩,rfl,rfl⟩

/-- The all-space inhomogeneous Cauchy problem with a capped source. This is
also the continuation of its differential expression to either momentum sheet. -/
theorem matched_wave {s b L a h : ℝ} (hL : 0<L) (p : ℂ)
    (hdisp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a)
    (he : E s a-p^2≠0) (hh : (h:ℂ)^2+p^2≠0)
    (hf : Square.V s b L (p^2)-I*p*Square.U s b L (p^2)≠0) :
    ∃ u : Forced (potential s b L) (p^2) (source L a h), u.y 0=0 ∧
      (∀ x < 1, u.y x = A (E s a) (p^2)*(Real.sin (a*x):ℂ)+C s b L a h p*Square.well s x (p^2)) ∧
      (∀ x, 1 ≤ x → x < 1+L → u.y x =
        A (E s a) (p^2)*localWave a h x+C s b L a h p*Square.U s b (x-1) (p^2)) ∧
      ∀ x, 1+L ≤ x → u.y x =
        D s b L a h p*incident p (1+L) x+(B h (p^2)*exitValue L a h)*decay h (1+L) x := by
  let z := p^2
  let e := E s a
  let a0 := A e z
  let c0 := C s b L a h p
  have ha : a0*(e-z)=1 := inv_mul_cancel₀ he
  let w := fun x : ℝ => (Real.sin (a*x):ℂ)
  let dw := fun x : ℝ => ((a*Real.cos (a*x):ℝ):ℂ)
  have hw (x : ℝ) : HasDerivAt w (dw x) x ∧ HasDerivAt dw ((((s^2:ℝ):ℂ)-e)*w x) x := by
    have d := (hasDerivAt_id x).const_mul a
    refine ⟨d.sin.ofReal_comp.congr_deriv (by dsimp [dw]; push_cast; ring),
      (d.cos.const_mul a).ofReal_comp.congr_deriv ?_⟩
    dsimp [w,e,E]
    push_cast
    ring
  have hwR (x : ℝ) := well_ode s z x
  obtain ⟨l,ly,lv⟩ := forced_sum (A:=a0) (C:=c0) (W:=s^2) hw
    (fun x => by simpa using hwR x) ha
  let y := localWave a h
  let v := fun x => -(h:ℂ)*y x
  have hy1 (x : ℝ) : HasDerivAt y (v x) x := by
    apply ((decay_deriv h 1 x).const_mul (Real.sin a:ℂ)).congr_deriv
    dsimp [v,y,localWave]; ring
  have hy (x : ℝ) : HasDerivAt y (v x) x ∧ HasDerivAt v ((((b^2:ℝ):ℂ)-e)*y x) x := by
    refine ⟨hy1 x,((hy1 x).const_mul (-(h:ℂ))).congr_deriv ?_⟩
    have hh : (b:ℂ)^2-(h:ℂ)^2=e := by dsimp [e,E]; exact_mod_cast hdisp
    dsimp [v]; push_cast; linear_combination -(y x)*hh
  let r := fun x : ℝ => Square.U s b (x-1) z
  let d := fun x : ℝ => Square.V s b (x-1) z
  have hr (x : ℝ) : HasDerivAt r (d x) x ∧ HasDerivAt d ((((b^2:ℝ):ℂ)-z)*r x) x := by
    have H := (rectangular_regular_ode s b z (x-1)).2
    have trans : HasDerivAt (fun t : ℝ => t-1) 1 x := (hasDerivAt_id x).sub_const 1
    exact ⟨by simpa [r,d,Function.comp_def] using H.1.scomp x trans,
      by simpa [r,Function.comp_def] using H.2.scomp x trans⟩
  obtain ⟨m,my,mv⟩ := forced_sum (A:=a0) (C:=c0) (W:=b^2) hy hr ha
  have hi : l.y 1=m.y 1 := by
    rw [ly,my]
    simp [w,y,localWave,decay,r,Square.U,(regular_zero b z).1,(regular_zero b z).2]
  have hd : l.v 1=m.v 1 := by
    rw [lv,mv]
    have hmC := congrArg Complex.ofReal hm
    push_cast at hmC
    simp [dw,v,y,localWave,decay,d,Square.V,(regular_zero b z).1,(regular_zero b z).2,hmC]
  let mid := splice 1 l m hi hd
  let R := 1+L
  let c := exitValue L a h
  let out := MovingGreen.exterior p h R c (D s b L a h p) hh
  have yc : y R = c := by simp [y,localWave,decay,R,c,exitValue]
  have jr : 1 ≤ R := by dsimp [R]; linarith
  have hmY : mid.y R = out.y R := by
    change ProfileTransfer.join 1 l.y m.y R = _
    rw [ProfileTransfer.join,ite_eq_left jr,my]
    simp [out,MovingGreen.exterior,incident,decay,D,yc,r,R,c,z,a0,e,c0,B,div_eq_mul_inv]; ring
  have hmV : mid.v R = out.v R := by
    change ProfileTransfer.join 1 l.v m.v R = _
    rw [ProfileTransfer.join,ite_eq_left jr,mv]
    have coef : c0*(Square.V s b L z-I*p*Square.U s b L z)=
        ((h:ℂ)+I*p)*(a0-B h z)*c := div_mul_cancel₀ _ hf
    simp only [out,MovingGreen.exterior,incident,decay,sub_self,mul_zero,Complex.exp_zero,
      Real.exp_zero,Complex.ofReal_zero,Complex.ofReal_one,mul_one,v,yc,d,R,add_sub_cancel_left,D]
    change a0 * (-(h:ℂ)*c)+c0*Square.V s b L z =
      (c0*Square.U s b L z+(a0-B h z)*c)*(I*p)-(-c/((h:ℂ)^2+z))*(h:ℂ)
    dsimp [B] at coef ⊢
    simp only [div_eq_mul_inv]
    linear_combination coef
  let u := splice R mid out hmY hmV
  have readL (x : ℝ) (hx : x<1) : u.y x=a0*w x+c0*Square.well s x z := by
    have hxR : x<R := hx.trans_le jr
    simp [u,mid,splice,ProfileTransfer.join,not_le.mpr hxR,not_le.mpr hx,ly]
  refine ⟨u,?_,readL,?_,?_⟩
  · rw [readL _ zero_lt_one]
    simp [w,(regular_zero s z).1]
  · intro x hx hxR
    change ProfileTransfer.join R mid.y out.y x=_
    rw [ProfileTransfer.join,ite_eq_right (not_le.mpr hxR)]
    change ProfileTransfer.join 1 l.y m.y x=_
    rw [ProfileTransfer.join,ite_eq_left hx,my]
  · intro x hx
    change ProfileTransfer.join R mid.y out.y x=_
    rw [ProfileTransfer.join,ite_eq_left hx]
    simp [out,MovingGreen.exterior,B,c,div_eq_mul_inv]; ring


theorem source_eq {L : ℝ} (hL : 0 ≤ L) (a h x : ℝ) :
    source L a h x = if 1 ≤ x then localWave a h x else (Real.sin (a*x):ℂ) := by
  unfold source ProfileTransfer.join
  by_cases hr : 1+L ≤ x
  · have hx : 1 ≤ x := by linarith
    simp only [ite_eq_left hr,ite_eq_left hx,localWave,exitValue,decay,← Complex.ofReal_mul]
    congr 1
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  · simp [hr]

theorem source_memLp {L h : ℝ} (hL : 0 ≤ L) (hh : 0<h) (a : ℝ) :
    MemLp (source L a h) 2 halfLineMeasure := by
  have hc : Continuous (source L a h) := by
    simp_rw [funext (source_eq hL a h)]
    apply continuous_if_le continuous_const continuous_id
    · exact (continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
        (decay_deriv h 1 x).continuousAt)).continuousOn
    · fun_prop
    · intro x hx
      change 1 = x at hx
      subst x
      simp [localWave,decay]
  apply continuous_memLp_two_of_exp_norm_tail hc zero_le_one hh (C:=‖(Real.sin a:ℂ)‖)
  intro x hx
  simp only [source_eq hL,ite_eq_left hx,localWave,decay,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  ring

theorem cap_source_normalized {q L : ℝ} (hL : 0≤L) (x : ℝ) :
    let a := asymptoticReferenceRoot q
    let h := barrierMomentum q a
    ((capMode a h x:ℝ):ℂ)=(Real.sqrt (capNormSq a h):ℂ)⁻¹*source L a h x := by
  dsimp only
  rw [source_eq hL]
  unfold capMode
  split_ifs <;> simp [localWave,decay]

theorem bounded (s b L : ℝ) : MemLp (fun x => (potential s b L x:ℂ)) ∞ halfLineMeasure := by
  have finite : ProfileTransfer.FiniteProfile (potential s b L) :=
    .glue (1+L) (.glue 1 (.smooth continuous_const) continuous_const) continuous_const
  apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp finite.measurable).aestronglyMeasurable
    (s^2+b^2)
  apply Eventually.of_forall
  intro x
  change ‖((potential s b L x):ℂ)‖ ≤ _
  simp only [potential,ProfileTransfer.join]
  split_ifs <;> simp only [Complex.ofReal_zero,norm_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s),abs_of_nonneg (sq_nonneg b)] <;> nlinarith [sq_nonneg s,sq_nonneg b]

/-- The piecewise matched wave, including its entire exterior. -/
def value (s b L a h : ℝ) (p : ℂ) (x : ℝ) :=
  if 1+L ≤ x then D s b L a h p*incident p (1+L) x+
    (B h (p^2)*exitValue L a h)*decay h (1+L) x
  else if 1 ≤ x then A (E s a) (p^2)*localWave a h x+
    C s b L a h p*Square.U s b (x-1) (p^2)
  else A (E s a) (p^2)*(Real.sin (a*x):ℂ)+C s b L a h p*Square.well s x (p^2)

/-- At nonreal physical energies the matched three-region formula is the
actual bounded inverse of the Dirichlet Hamiltonian applied to the cap. -/
theorem actual_resolvent {s b L a h : ℝ} (hL : 0<L) (hh : 0<h)
    (hdisp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a)
    {p : ℂ} (hp : 0<p.im) (hz : (p^2).im≠0)
    (hf : Square.V s b L (p^2)-I*p*Square.U s b L (p^2)≠0) :
    let f := (source_memLp hL.le hh a).toLp (source L a h)
    (MovingEvolution.halfLineResolvent (MovingEvolution.DirichletFamily.fixed (potential s b L) (bounded s b L))
      0 (p^2) hz f : ℝ → ℂ) =ᵐ[halfLineMeasure] value s b L a h p := by
  have he : E s a-p^2≠0 := by
    intro H
    have T := congrArg Complex.im (sub_eq_zero.mp H).symm
    exact hz (T.trans (Complex.ofReal_im _))
  have hn : (h:ℂ)^2+p^2≠0 := by
    intro H
    have T := congrArg Complex.im H
    exact hz (by simpa [← Complex.ofReal_pow] using T)
  obtain ⟨u,hwall,hwell,hbar,hext⟩ := matched_wave hL p hdisp hm he hn hf
  let R := 1+L
  let c := D s b L a h p
  let d := B h (p^2)*exitValue L a h
  let inc := fun x => c*incident p R x
  have hr : 0 ≤ R := by dsimp [R]; linarith
  have ci : Continuous inc := continuous_const.mul (continuous_iff_continuousAt.mpr
    fun x => (incident_deriv p R x).continuousAt)
  have hi : MemLp inc 2 halfLineMeasure := by
    apply continuous_memLp_two_of_exp_norm_tail ci hr hp (C:=‖c‖)
    intro x _
    simp [inc,incident,Complex.norm_exp,Complex.mul_re,Complex.mul_im,mul_comm]
  have hd : MemLp (fun x => u.y x-inc x) 2 halfLineMeasure := by
    apply continuous_memLp_two_of_exp_norm_tail (u.cy.fun_sub ci) hr hh (C:=‖d‖)
    intro x hx
    rw [hext x hx]
    change ‖inc x+d*decay h R x-inc x‖=_
    rw [add_sub_cancel_left,decay,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm]
  have hu : MemLp u.y 2 halfLineMeasure :=
    (memLp_congr_ae (Eventually.of_forall (fun x => sub_add_cancel (u.y x) (inc x)))).mp (hd.add hi)
  have hg := PaperGreen.forced_graph (bounded s b L) u hwall hu (source_memLp hL.le hh a)
  have id := PaperDirichletFamily.resolvent_eq_of_graph (bounded s b L) hz hg
  dsimp only
  rw [id]
  apply hu.coeFn_toLp.trans
  apply Eventually.of_forall
  intro x
  unfold value
  split_ifs with h₁ h₂
  · exact hext x h₁
  · exact hbar x h₂ (lt_of_not_ge h₁)
  · exact hwell x (lt_of_not_ge h₂)

end CapSolve
end ABCFormal.PaperOffset
