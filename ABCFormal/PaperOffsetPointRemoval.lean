import ABCFormal.PaperOffsetRemoval

/-! Joint removal of the cap-energy singularity in the full observed well
wave. Duhamel's integral carries the spatial dependence without division by
an energy difference. -/
noncomputable section
namespace ABCFormal.PaperOffset.CapSolve
open Complex Set Filter MeasureTheory Twilight CapWave Square
open scoped Topology Interval

def convolution (s a : ℝ) (z : ℂ) (x : ℝ) :=
  ∫ y in (0:ℝ)..x, well s (x-y) z*(Real.sin (a*y):ℂ)

private theorem convolution_cont (s a : ℝ) :
    Continuous (fun v : ℂ × ℝ => convolution s a (v.1^2) v.2) := by
  let f := fun (v : ℂ × ℝ) (y : ℝ) => well s (v.2-y) (v.1^2)*(Real.sin (a*y):ℂ)
  have cp : Continuous (fun v : (ℂ × ℝ) × ℝ => (v.1.1^2,v.1.2-v.2)) :=
    ((continuous_fst.comp continuous_fst).pow 2).prodMk ((continuous_snd.comp continuous_fst).sub continuous_snd)
  have cf : Continuous f.uncurry := ((well_joint s).1.comp cp).mul
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ:=volume) (a₀:=0) cf continuous_snd

/-- The regular solution propagated against the cap satisfies this identity
at every energy. Both sides vanish at the preparation energy. -/
theorem convolution_identity (s a : ℝ) (z : ℂ) (x : ℝ) :
    (E s a-z)*convolution s a z x = (a:ℂ)*well s x z-(Real.sin (a*x):ℂ) := by
  let r := fun y : ℝ => well s (x-y) z
  let d := fun y : ℝ => wellD s (x-y) z
  let g := fun y : ℝ => (Real.sin (a*y):ℂ)
  let v := fun y : ℝ => ((a*Real.cos (a*y):ℝ):ℂ)
  have O (y : ℝ) := (rectangular_regular_ode s 0 z (x-y)).1
  have xx (y : ℝ) : HasDerivAt (fun y : ℝ => x-y) (-1) y := by simpa using (hasDerivAt_id y).const_sub x
  have G (y : ℝ) : HasDerivAt g (v y) y := by
    apply (((hasDerivAt_id y).const_mul a).sin.ofReal_comp).congr_deriv
    dsimp [v]; push_cast; ring
  have W (y : ℝ) : HasDerivAt v (-((a:ℂ)^2)*g y) y := by
    apply ((((hasDerivAt_id y).const_mul a).cos.const_mul a).ofReal_comp).congr_deriv
    dsimp [g]; push_cast; ring
  let F := fun y => d y*g y+r y*v y
  have der (y : ℝ) : HasDerivAt F (-(E s a-z)*(r y*g y)) y := by
    have R := (O y).1.scomp y (xx y)
    have D := (O y).2.scomp y (xx y)
    apply ((D.mul (G y)).add (R.mul (W y))).congr_deriv
    simp only [neg_smul,one_smul,Function.comp_apply, r, E]; push_cast; ring
  have rg : Continuous (fun y => r y*g y) := (continuous_iff_continuousAt.mpr
    fun y => ((O y).1.scomp y (xx y)).continuousAt).mul (continuous_iff_continuousAt.mpr fun y => (G y).continuousAt)
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x) (fun y _ => der y)
    ((continuous_const.mul rg).intervalIntegrable (μ:=volume) 0 x)
  rw [intervalIntegral.integral_const_mul] at I
  have h0 : well s 0 z=0 := by rw [well,energyBarrierSine_eq _ (energySqrt_sq _)]; simp [sinhOverK]
  have hd : wellD s 0 z=1 := by rw [wellD,energyBarrierCosine_eq _ (energySqrt_sq _)]; simp
  simp only [F,d,g,r,v,sub_self,sub_zero,mul_zero,Real.sin_zero,Real.cos_zero,ofReal_zero,zero_mul,mul_one,hd,h0,one_mul,add_zero,zero_add] at I
  change (E s a-z)*(∫ y in (0:ℝ)..x,r y*g y) = _
  linear_combination -I

private theorem amp_analytic {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L) (t : ℝ) :
    AnalyticAt ℂ (amp s b L a h) (t:ℂ) := by
  let p := (t:ℂ)
  have sq : AnalyticAt ℂ (fun z : ℂ => z^2) p := analyticAt_id.pow 2
  have hu : AnalyticAt ℂ (U s b L) (p^2) := ((wellD_analytic ..).mul (well_analytic ..)).add ((well_analytic ..).mul (wellD_analytic ..))
  have hv : AnalyticAt ℂ (V s b L) (p^2) := ((((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)).mul (well_analytic ..))).add
    ((wellD_analytic ..).mul (wellD_analytic ..))
  have ip : AnalyticAt ℂ (fun p : ℂ => I*p) p := analyticAt_const.mul analyticAt_id
  exact ((analyticAt_const.add ip).mul analyticAt_const).div ((hv.comp (f:=fun z : ℂ => z^2) sq).sub
    (ip.mul (hu.comp (f:=fun z : ℂ => z^2) sq))) (wall_real_ne hs hb hL t)

private theorem regularized_slope {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (ha : 0<a) (hh : 0<h) (disp : b^2-h^2=a^2+s^2) (match' : a*Real.cos a = -h*Real.sin a) (t : ℝ) :
    ∃ d : ℂ → ℂ, AnalyticAt ℂ d (t:ℂ) ∧
      ∀ p, E s a-p^2≠0 → d p=(a:ℂ)*A (E s a) (p^2)+C s b L a h p := by
  let f := fun p : ℂ => (a:ℂ)+amp s b L a h p
  have aa := amp_analytic (a:=a) (h:=h) hs hb hL t
  have af : AnalyticAt ℂ f (t:ℂ) := analyticAt_const.add aa
  have nz : (h:ℂ)^2+(t:ℂ)^2≠0 := by
    rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have aB : AnalyticAt ℂ (fun p : ℂ => B h (p^2)) (t:ℂ) := ((analyticAt_const.add (analyticAt_id.pow 2)).inv nz).neg
  suffices ∃ q : ℂ → ℂ, AnalyticAt ℂ q (t:ℂ) ∧ ∀ p, E s a-p^2≠0 → q p=A (E s a) (p^2)*f p by
    obtain ⟨q,aq,eq⟩ := this
    refine ⟨fun p => q p-B h (p^2)*amp s b L a h p,aq.sub (aB.mul aa),?_⟩
    intro p hp; dsimp only; rw [eq p hp]; simp only [C,f,amp,wall]; ring
  by_cases he : (t:ℂ)^2=E s a
  · have nt : (t:ℂ)≠0 := by
      intro eq; rw [eq,zero_pow (by decide : 2≠0)] at he
      exact (Complex.ofReal_ne_zero.mpr (show 0<a^2+s^2 by positivity).ne') he.symm
    have zf : f (t:ℂ)=0 := by dsimp [f]; rw [amp_matched ha hh disp match' he (wall_real_ne hs hb hL t),add_neg_cancel]
    refine ⟨fun p => -(dslope f (t:ℂ) p)/(p+(t:ℂ)),(analyticAt_dslope_of_analyticAt af af).neg.div
      (analyticAt_id.add analyticAt_const) (by change (t:ℂ)+(t:ℂ)≠0; intro H; apply nt; linear_combination H/2),?_⟩
    intro p hn
    have hp : p≠(t:ℂ) := by rintro rfl; exact hn (sub_eq_zero.mpr he.symm)
    have hm : p+(t:ℂ)≠0 := by intro eq; apply hn; rw [← he]; linear_combination (-(p-(t:ℂ)))*eq
    rw [←he] at hn ⊢
    simp only [dslope_of_ne f hp,_root_.slope,vsub_eq_sub,zf,sub_zero,smul_eq_mul,A]
    field_simp [sub_ne_zero.mpr hp,hm,hn]; ring
  · exact ⟨_,((analyticAt_const.sub (analyticAt_id.pow 2)).inv (sub_ne_zero.mpr (Ne.symm he))).mul af, fun _ _ => rfl⟩

/-- One neighborhood in momentum works for all observation points, including
at the cap energy. The extension is jointly continuous in momentum and space. -/
theorem well_regularized {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (ha : 0<a) (hh : 0<h) (disp : b^2-h^2=a^2+s^2) (match' : a*Real.cos a = -h*Real.sin a) (t : ℝ) :
    ∃ W : ℂ → ℝ → ℂ, (∀ x, ContinuousAt W.uncurry ((t:ℂ),x)) ∧
      (∀ p, Continuous (W p)) ∧
      (∀ p, E s a-p^2≠0 → ∀ x, W p x = A (E s a) (p^2)*(Real.sin (a*x):ℂ)+C s b L a h p*well s x (p^2)) := by
  obtain ⟨d,ad,eq⟩ := regularized_slope hs hb hL ha hh disp match' t
  let W := fun p x => d p*well s x (p^2)-convolution s a (p^2) x
  have cc := convolution_cont s a
  have ck : Continuous (fun v : ℂ × ℝ => well s v.2 (v.1^2)) :=
    (well_joint s).1.comp ((continuous_fst.pow 2).prodMk continuous_snd)
  have dp (x : ℝ) : ContinuousAt (fun v : ℂ × ℝ => d v.1) ((t:ℂ),x) :=
    ContinuousAt.comp (g:=d) (f:=(Prod.fst : ℂ × ℝ → ℂ)) (x:=((t:ℂ),x)) ad.continuousAt continuous_fst.continuousAt
  refine ⟨W,fun x => ((dp x).mul ck.continuousAt).sub cc.continuousAt,?_,?_⟩
  · intro p
    have cp : Continuous (fun x : ℝ => (p,x)) := continuous_const.prodMk continuous_id
    have cx : Continuous (fun x : ℝ => well s x (p^2)) :=
      ck.comp (f:=fun x : ℝ => (p,x)) cp
    have cv : Continuous (fun x : ℝ => convolution s a (p^2) x) :=
      cc.comp (f:=fun x : ℝ => (p,x)) cp
    have dd : Continuous (fun _ : ℝ => d p) := continuous_const
    exact (dd.mul cx).sub cv
  intro p hp x
  have I := convolution_identity s a (p^2) x
  dsimp [W]; rw [eq p hp]; unfold A
  field_simp [hp]
  simp only [Complex.ofReal_sin,Complex.ofReal_mul] at I ⊢
  linear_combination -I

end ABCFormal.PaperOffset.CapSolve
