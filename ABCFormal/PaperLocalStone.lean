import ABCFormal.PaperSmearedBoundary
import ABCFormal.PaperDirichletFamily

/-! Weak positive-energy Stone density of a signed bounded compact potential.
The resolvent pairing, including the compact energy integral, is taken on
the actual half-line operator. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Complex Filter Set MeasureTheory Twilight MovingEvolution MovingBoundary
open scoped Topology Interval ENNReal ComplexConjugate
set_option maxHeartbeats 850000

def compactTestVector {f : ℝ → ℂ} (hf : Continuous f) (cf : HasCompactSupport f) : HalfLineSpace :=
  (hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) cf).toLp f

theorem smeared_resolvent {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure) {b : ℝ} (hb : 0<b)
    (ext : ∀ x, b<x → V x=0) {p : ℂ} (hp : 0<p.im) (hz : (p^2).im ≠ 0)
    {f g : ℝ → ℂ} (hf : Continuous f) (cf : HasCompactSupport f) (hg : Continuous g)
    (cg : HasCompactSupport g) {R : ℝ} (hR : 0≤R)
    (sf : ∀ x, R≤x → f x=0) (sg : ∀ x, R≤x → g x=0) :
    @inner ℂ HalfLineSpace _ (compactTestVector hg cg)
      (totalHalfLineResolvent (DirichletFamily.fixed V hv) 0 (p^2) (compactTestVector hf cf)) =
      smeared (continuous_primitive loc) b R f g p := by
  obtain ⟨u,graph,repr⟩ := measurable_kernel_graph loc hv ext hp (jost_nonreal_ne_zero loc hv hb ext hp hz) hf cf
  have rh : halfLineResolvent (DirichletFamily.fixed V hv) 0 (p^2) hz (compactTestVector hf cf) = u := PaperDirichletFamily.resolvent_eq_of_graph hv hz graph
  rw [totalHalfLineResolvent_of_nonreal _ _ _ hz,rh,L2.inner_def]
  let K := kernel (continuous_primitive loc) b p
  let S := fun x => ∫ y in Ioi (0:ℝ), K x y*f y
  have he : (fun x => @inner ℂ ℂ _ (compactTestVector hg cg x) (u x)) =ᵐ[halfLineMeasure] fun x => conj (g x)*S x := by
    filter_upwards [(hg.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) cg).coeFn_toLp,repr] with x h1 h2
    change (compactTestVector hg cg) x=g x at h1
    rw [RCLike.inner_apply',h1,h2]
  rw [integral_congr_ae he]
  change (∫ x in Ioi (0:ℝ), conj (g x)*S x) = _
  rw [PaperGreen.truncate_integral (g:=fun x => conj (g x)*S x) hR (fun x h => by simp [sg x h])]
  apply intervalIntegral.integral_congr
  intro x _
  apply congrArg (conj (g x)*·)
  exact PaperGreen.truncate_integral hR (fun y h => by simp [sf y h])

def densityKernel (V : ℝ → ℝ) (loc : LocallyIntegrable V volume) (b E x y : ℝ) :=
  let s := column (continuous_primitive loc) (E:ℂ) (0,1)
  let F := PaperGreenAlgebra.F (s.y b) (s.slope b)
  let t := (Real.sqrt E:ℂ)
  t*s.y x*s.y y/((Real.pi:ℂ)*F t*F (-t))

def testedDensity {V : ℝ → ℝ} (loc : LocallyIntegrable V volume) (b R : ℝ) (f g : ℝ → ℂ) (E : ℝ) :=
  ∫ x in (0:ℝ)..R, conj (g x)* ∫ y in (0:ℝ)..R, densityKernel V loc b E x y*f y

private theorem kernel_space {Q : ℝ → ℝ} (hQ : Continuous Q) (b : ℝ) (p : ℂ) :
    Continuous ((kernel hQ b p).uncurry) := by
  let s := column hQ (p^2) (0,1)
  let o := jost hQ p b
  have S : Continuous s.y := continuous_iff_continuousAt.mpr fun x => (s.dy x).continuousAt
  have O : Continuous o.y := continuous_iff_continuousAt.mpr fun x => (o.dy x).continuousAt
  exact ((S.comp (continuous_fst.min continuous_snd)).mul (O.comp (continuous_fst.max continuous_snd))).div_const _

private theorem at_zero {V : ℝ → ℝ} (loc : LocallyIntegrable V volume) (b R : ℝ)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {E : ℝ} (hE : 0<E) :
    let M := smeared (continuous_primitive loc) b R f g
    (M (Real.sqrt E) - M (-(Real.sqrt E:ℂ)))/(2*(Real.pi:ℂ)*I) = testedDensity loc b R f g E := by
  let hQ := continuous_primitive loc
  let t := (Real.sqrt E:ℂ)
  let D := 2*(Real.pi:ℂ)*I
  let K := kernel hQ b
  let inn := fun p x => ∫ y in (0:ℝ)..R, K p x y * f y
  have cs (p : ℂ) : Continuous (inn p) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun x y => K p x y*f y) ((kernel_space hQ b p).mul (hf.comp continuous_snd)) 0 R
  have cg (p : ℂ) : IntervalIntegrable (fun x => conj (g x)*inn p x) volume 0 R := ((continuous_conj.comp hg).mul (cs p)).intervalIntegrable (μ:=volume) 0 R
  have ck (p : ℂ) (x : ℝ) : IntervalIntegrable (fun y => K p x y*f y) volume 0 R := (((kernel_space hQ b p).comp (continuous_const (y:=x) |>.prodMk continuous_id)).mul hf).intervalIntegrable (μ:=volume) 0 R
  have eq (x y : ℝ) : (K t x y-K (-t) x y)/D = densityKernel V loc b E x y := by
    have h := physical_kernel_jump loc b (Real.sqrt_pos.mpr hE).ne' x y
    dsimp only at h
    have he : ((Real.sqrt E:ℂ)^2) = (E:ℂ) := by rw [← Complex.ofReal_pow,Real.sq_sqrt hE.le]
    rwa [he] at h
  dsimp only
  change ((∫ x in (0:ℝ)..R, conj (g x)*inn t x)-(∫ x in (0:ℝ)..R,conj (g x)*inn (-t) x))/D = _
  rw [←intervalIntegral.integral_sub (cg t) (cg (-t)),←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr; intro x _
  dsimp only
  rw [←mul_sub, mul_div_assoc]
  apply congrArg (conj (g x)*·)
  change ((∫ y in (0:ℝ)..R,K t x y*f y)-(∫ y in (0:ℝ)..R,K (-t) x y*f y))/D = _
  rw [←intervalIntegral.integral_sub (ck t x) (ck (-t) x),←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr; intro y _
  dsimp only
  rw [←eq]
  ring

private theorem tested_jump {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure) {b : ℝ} (hb : 0<b)
    (ext : ∀ x, b<x → V x=0) {f g : ℝ → ℂ} (hf : Continuous f) (cf : HasCompactSupport f)
    (hg : Continuous g) (cg : HasCompactSupport g) {R : ℝ} (hR : 0≤R)
    (sf : ∀ x, R≤x → f x=0) (sg : ∀ x, R≤x → g x=0) (w : ℝ) {η : ℝ} (hη : 0<η) :
    let M := smeared (continuous_primitive loc) b R f g
    scalarJump (DirichletFamily.fixed V hv) 0 (compactTestVector hf cf) (compactTestVector hg cg) w η =
      M (momentum true w η) - M (momentum false w η) := by
  have hi (k : Bool) : ((momentum k w η)^2).im ≠ 0 := by
    rw [momentum_sq k w hη.le]; cases k <;> simp [energyPoint,hη.ne']
  have H (k : Bool) := smeared_resolvent loc hv hb ext (momentum_im_pos k w hη) (hi k) hf cf hg cg hR sf sg
  have A := H true
  have B := H false
  simp only [momentum_sq _ w hη.le,energyPoint,ite_true,Bool.false_eq_true,ite_false,ofReal_neg,neg_mul,
    ← sub_eq_add_neg] at A B
  have sub_apply (S T : HalfLineSpace →L[ℂ] HalfLineSpace) (u : HalfLineSpace) :
      (S-T) u = S u - T u := rfl
  dsimp only [scalarJump,actualResolventJump]
  rw [sub_apply,inner_sub_right,A,B]

private def clamped (a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (max a v.2,|v.1|)

private theorem clamped_continuous (a : ℝ) : Continuous (clamped a) := by
  have cf : Continuous (Prod.fst : ℝ × ℝ → ℝ) := continuous_fst
  have cs : Continuous (Prod.snd : ℝ × ℝ → ℝ) := continuous_snd
  have cl : Continuous (fun _ : ℝ × ℝ => a) := continuous_const
  have c₁ : Continuous (fun v : ℝ × ℝ => max a v.2) := cl.max cs
  have c₂ : Continuous (fun v : ℝ × ℝ => |v.1|) := _root_.continuous_abs.comp cf
  exact c₁.prodMk c₂

private def sheet (k : Bool) (v : ℝ × ℝ) := momentum k v.1 v.2

private theorem clamped_sheet_continuous (a : ℝ) (k : Bool) :
    Continuous ((sheet k) ∘ (clamped a)) := by
  have c : Continuous (sheet k) := momentum_continuous k
  exact c.comp (clamped_continuous a)

/-- Local Stone inversion in weak form. Compact energy intervals may lie
anywhere in the open continuum; no sign condition is imposed on the potential.
The limit is the integral of the rank-one spatial density against both tests. -/
theorem compact_energy_stone {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure) {b : ℝ} (hb : 0<b)
    (ext : ∀ x, b<x → V x=0) {f g : ℝ → ℂ} (hf : Continuous f) (cf : HasCompactSupport f)
    (hg : Continuous g) (cg : HasCompactSupport g) {R : ℝ} (hR : 0≤R)
    (sf : ∀ x, R≤x → f x=0) (sg : ∀ x, R≤x → g x=0) {a d : ℝ} (ha : 0<a) (hd : a≤d) :
    Tendsto (fun η : ℝ => ∫ w in a..d, scalarJump (DirichletFamily.fixed V hv) 0
      (compactTestVector hf cf) (compactTestVector hg cg) w η / (2*(Real.pi:ℂ)*I)) (𝓝[>] 0)
      (𝓝 (∫ w in a..d, testedDensity loc b R f g w)) := by
  let hQ := continuous_primitive loc
  let M := smeared hQ b R f g
  let m := fun (k : Bool) (v : ℝ × ℝ) => momentum k (max a v.2) |v.1|
  have cm (k : Bool) : Continuous (m k) := clamped_sheet_continuous a k
  have nc (k : Bool) (v : ℝ × ℝ) : (jost hQ (m k v) b).y 0 ≠ 0 := by
    let w := max a v.2
    have hw : 0<w := ha.trans_le (le_max_left ..)
    by_cases h : v.1=0
    · dsimp only [m]; rw [h,abs_zero,momentum_at_nonneg k hw.le]
      cases k
      · rw [←Complex.ofReal_neg]
        exact jost_real_ne_zero hQ b (neg_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne')
      · exact jost_real_ne_zero hQ b (Real.sqrt_pos.mpr hw).ne'
    · have hη := abs_pos.mpr h
      have hn : ((m k v)^2).im ≠ 0 := by
        dsimp [m]; rw [momentum_sq k _ hη.le]; cases k <;> simp [energyPoint,hη.ne']
      exact jost_nonreal_ne_zero loc hv hb ext (momentum_im_pos k w hη) hn
  have cM (k : Bool) : Continuous (fun v => M (m k v)) :=
    continuous_iff_continuousAt.mpr fun v => (smeared_continuousAt hQ b R hf hg (nc k v)).comp (cm k).continuousAt
  let G := fun (η w : ℝ) => (M (m true (η,w))-M (m false (η,w)))/(2*(Real.pi:ℂ)*I)
  have cG : Continuous G.uncurry := ((cM true).sub (cM false)).div_const _
  have cc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) cG a d
  have wl {η : ℝ} (hη : 0<η) {w : ℝ} (hw : w∈uIcc a d) :
      scalarJump (DirichletFamily.fixed V hv) 0 (compactTestVector hf cf) (compactTestVector hg cg) w η/(2*(Real.pi:ℂ)*I) = G η w := by
    rw [uIcc_of_le hd] at hw
    simp only [G,m,abs_of_pos hη,max_eq_right hw.1]
    rw [tested_jump loc hv hb ext hf cf hg cg hR sf sg w hη]
  have eq0 : (∫ w in a..d, G 0 w) = ∫ w in a..d, testedDensity loc b R f g w := by
    apply intervalIntegral.integral_congr; intro w hw
    rw [uIcc_of_le hd] at hw
    simp only [G,m,abs_zero,max_eq_right hw.1,momentum_at_nonneg _ (ha.le.trans hw.1),ite_true,Bool.false_eq_true,ite_false]
    exact at_zero loc b R hf hg (ha.trans_le hw.1)
  rw [←eq0]
  apply ((cc.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with η hη
  exact intervalIntegral.integral_congr (fun w hw => (wl hη hw).symm)

end ABCFormal.PaperMeasurableTransfer
