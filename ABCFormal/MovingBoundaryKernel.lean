import ABCFormal.MovingBoundaryRoot
import ABCFormal.MovingPhysicalSheet
import ABCFormal.ProfileCapGreenModel
import Mathlib.Analysis.ODE.Gronwall

/-! Compact-frequency continuity at the real spectrum, including threshold
and the cap preparation energy. The proof uses the ordered spatial formula,
which is regular at the cap energy. -/
noncomputable section
namespace ABCFormal.MovingBoundary
open Complex Set Filter MeasureTheory ProfileTransfer ProfileBasis ProfileCapGreen ProfileModel
open scoped Topology Interval

private theorem energy_bound {V : ℝ→ℝ} (u : Column V) {b M R : ℝ} (hM : ∀ x∈Icc 0 b, |V x|≤M)
    (hu : ∀ z, ‖(u.y z 0,u.v z 0)‖ ≤ 1) {z : ℂ} (hz : ‖z‖≤R) {x : ℝ} (hx : x∈Icc 0 b) :
    ‖u.y z x‖ ≤ Real.exp (max 1 (M+R)*b) := by
  let Y := fun t => (u.y z t,u.v z t)
  let A := fun t => ((V t:ℂ)-z)
  let Y' := fun t => (u.v z t,A t*u.y z t)
  let K := max 1 (M+R)
  have hK : 1≤K := le_max_left .. 
  have hk : 0≤K := zero_le_one.trans hK
  have hc : Continuous Y := (u.cy _).prodMk (u.cv _)
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le (δ:=1) (ε:=0) (K:=K)
    hc.continuousOn (fun t _ => (u.dy z t).prodMk (u.dv z t))
    (hu z) (fun t ht => by
      change ‖Y' t‖≤K*‖Y t‖+0
      rw [add_zero,Prod.norm_def]
      apply max_le
      · exact (norm_snd_le (Y t)).trans (le_mul_of_one_le_left (norm_nonneg _) hK)
      · change ‖A t*u.y z t‖ ≤ _
        rw [norm_mul]
        have ha : ‖A t‖≤K := (norm_sub_le _ _).trans (by
          rw [Complex.norm_real,Real.norm_eq_abs];exact (add_le_add (hM t (Ico_subset_Icc_self ht)) hz).trans (le_max_right ..))
        exact mul_le_mul ha (norm_fst_le (Y t)) (norm_nonneg _) hk) x hx
  rw [gronwallBound_ε0,one_mul,sub_zero] at hh
  exact (norm_fst_le (Y x)).trans (hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hk)))

private theorem local_bound (B : Barrier) (q : ℝ) (p : ℂ) :
    let b := B.a+B.d
    let u := B.regular q
    let n := B.greenBasis q
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ k in 𝓝 p, ∀ x ∈ Icc 0 b,
      ‖u.y (k^2) x‖ ≤ C ∧ ‖(outgoing n u b k).y x‖ ≤ C := by
  let b := B.a+B.d
  let u := B.regular q
  let n := B.greenBasis q
  let R := ‖p^2‖+1
  have hR : ∀ᶠ k : ℂ in 𝓝 p, ‖k^2‖ ≤ R :=
    (continuousAt_id.pow 2).norm.eventually_le_const (by dsimp [R]; linarith)
  obtain ⟨M,hM⟩ := B.bounded
  let M' := max 0 (q^2*M)
  have hM' (x : ℝ) (hx : x∈Icc 0 b) : |ProfileWall.potential B.U B.a q x| ≤ M' := by
    by_cases hi : B.a ≤ x
    · have ht : x-B.a∈Icc 0 B.d := ⟨sub_nonneg.mpr hi,by dsimp [b] at hx;linarith [hx.2]⟩
      simp only [ProfileWall.potential,ite_eq_left hi,abs_of_nonneg (mul_nonneg (sq_nonneg q) (B.nonneg _ ht))]
      exact (mul_le_mul_of_nonneg_left (hM _ ht) (sq_nonneg q)).trans (le_max_right ..)
    · simp [ProfileWall.potential,hi,M']
  let K := Real.exp (max 1 (M'+R)*b)
  let F := wall u b
  let H := originSlope n b
  have hF : ContinuousAt F p := (wall_diff u b p).continuousAt
  have hH : ContinuousAt H p :=
    ((continuousAt_const.mul continuousAt_id).mul (((n.ay b _).comp (analyticAt_id.pow 2)).continuousAt)).sub
      (((n.av b _).comp (analyticAt_id.pow 2)).continuousAt)
  have hK : 0≤K := (Real.exp_nonneg _)
  have hu (z : ℂ) : ‖(u.y z 0,u.v z 0)‖ ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := ProfileWall.regular_wall B.finite B.well_pos q z
    simp [u,ProfileModel.Barrier.regular,h₁,h₂,Prod.norm_def]
  have hn (z : ℂ) : ‖(n.y z 0,n.v z 0)‖ ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := B.greenBasis_initial q z
    simp [n,h₁,h₂,Prod.norm_def]
  refine ⟨max K ((‖F p‖+1)*K+(‖H p‖+1)*K), hK.trans (le_max_left ..), ?_⟩
  filter_upwards [hR,hF.norm.eventually_le_const (by linarith : ‖F p‖<‖F p‖+1),
    hH.norm.eventually_le_const (by linarith : ‖H p‖<‖H p‖+1)] with k hk hf hh x hx
  have hs := energy_bound u hM' hu hk hx
  have hc := energy_bound n hM' hn hk hx
  refine ⟨hs.trans (le_max_left ..), ?_⟩
  apply (norm_add_le _ _).trans
  simp only [norm_mul]
  exact (add_le_add (mul_le_mul hf hc (norm_nonneg _) (by positivity))
    (mul_le_mul hh hs (norm_nonneg _) (by positivity))).trans (le_max_right ..)

private def kernelValue (s o : ℂ → ℝ → ℂ) (F T : ℂ → ℂ) (f : ℝ → ℂ)
    (b : ℝ) (k : ℂ) (x : ℝ) : ℂ :=
  (o k x * (∫ y in (0:ℝ)..x, s k y*f y) + s k x * ((∫ y in x..b, o k y*f y) + T k))/F k

def kernel (B : Barrier) (q : ℝ) (p : ℂ) (f : ℝ→ℂ) (h : ℝ) : ℝ → ℂ :=
  let b := B.a+B.d
  let u := B.regular q
  let n := B.greenBasis q
  kernelValue (fun k : ℂ => u.y (k^2)) (fun k => (outgoing n u b k).y)
    (wall u b) (fun k => f b / ((h:ℂ)-I*k)) f b p

/-- Pairing against any integrable weight supported on the well. -/
def observed (B : Barrier) (q : ℝ) (f w : ℝ→ℂ) (h : ℝ) (p : ℂ) :=
  ∫ x in Ioc 0 B.a, w x * kernel B q p f h x

theorem kernel_spatial_continuous (B : Barrier) (q : ℝ) (p : ℂ) {f : ℝ→ℂ}
    (hf : Continuous f) (h : ℝ) : Continuous (kernel B q p f h) := by
  let b := B.a+B.d
  let s := (B.regular q).y (p^2)
  let o := (outgoing (B.greenBasis q) (B.regular q) b p).y
  have hs : Continuous s := (B.regular q).cy _
  have ho : Continuous o := (outgoing (B.greenBasis q) (B.regular q) b p).cy
  have h₁ := intervalIntegral.continuous_primitive (μ:=volume) ((hs.fun_mul hf).intervalIntegrable) (0:ℝ)
  have h₂ := (intervalIntegral.continuous_primitive (μ:=volume) ((ho.fun_mul hf).intervalIntegrable) b).fun_neg
  simp_rw [← intervalIntegral.integral_symm] at h₂
  exact ((ho.fun_mul h₁).fun_add (hs.fun_mul (h₂.fun_add continuous_const))).div_const _

theorem observed_integrable (B : Barrier) (q : ℝ) (p : ℂ) {f w : ℝ→ℂ} (hf : Continuous f)
    (hw : IntegrableOn w (Ioc 0 B.a)) (h : ℝ) :
    IntegrableOn (fun x => w x * kernel B q p f h x) (Ioc 0 B.a) := by
  have hc := kernel_spatial_continuous B q p hf h
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 B.a) hc.continuousOn
  apply (hw.norm.mul_const M).mono' (hw.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
  change ‖w x * kernel B q p f h x‖ ≤ _
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM x (Ioc_subset_Icc_self hx)) (norm_nonneg _)

private theorem primitive_norm {F : ℝ → ℂ} {u v b C : ℝ}
    (h0 : 0≤u) (hu : u≤v) (hv : v≤b) (hC : 0≤C) (hF : ∀ y ∈ Icc 0 b, ‖F y‖≤C) :
    ‖∫ y in u..v, F y‖ ≤ C*b := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (f:=F) (a:=u) (b:=v) (C:=C)
    (fun y hy => by rw [uIoc_of_le hu] at hy; exact hF y ⟨h0.trans hy.1.le,hy.2.trans hv⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith) hC)

private theorem primitive_cont {A : ℂ → ℝ → ℂ} {f : ℝ→ℂ} {p : ℂ} {u v b C : ℝ}
    (h0 : 0≤u) (hu : u≤v) (hv : v≤b) (hf : Continuous f)
    (hA : ∀ k, Continuous (A k)) (hk : ∀ x, ContinuousAt (fun k => A k x) p)
    (hC : ∀ᶠ k in 𝓝 p, ∀ y∈Icc 0 b, ‖A k y‖≤C) :
    ContinuousAt (fun k => ∫ y in u..v, A k y*f y) p := by
  apply intervalIntegral.continuousAt_of_dominated_interval (bound:=fun y => C*‖f y‖)
    (Eventually.of_forall (fun k => ((hA k).fun_mul hf).aestronglyMeasurable))
  · filter_upwards [hC] with k h
    exact ae_of_all _ fun y hy => by
      rw [uIoc_of_le hu] at hy
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h y ⟨h0.trans hy.1.le,hy.2.trans hv⟩) (norm_nonneg _)
  · exact (continuous_const.mul hf.norm).intervalIntegrable ..
  · exact ae_of_all _ fun y _ => (hk y).mul continuousAt_const

set_option maxHeartbeats 1000000 in
private theorem integral_kernel_continuous {s o : ℂ → ℝ → ℂ} {F T : ℂ → ℂ}
    {f w : ℝ → ℂ} {a b C : ℝ} {p : ℂ} (hab : a ≤ b) (hb : 0 ≤ b)
    (hf : Continuous f) (hw : IntegrableOn w (Ioc 0 a))
    (hF : F p ≠ 0) (cT : ContinuousAt T p) (cF : ContinuousAt F p)
    (cs : ∀ x, ContinuousAt (fun k => s k x) p) (co : ∀ x, ContinuousAt (fun k => o k x) p)
    (sx : ∀ k, Continuous (s k)) (ox : ∀ k, Continuous (o k))
    (hC : 0 ≤ C) (hCk : ∀ᶠ k in 𝓝 p, ∀ x ∈ Icc 0 b, ‖s k x‖ ≤ C ∧ ‖o k x‖ ≤ C)
    (cx : ∀ k, Continuous (kernelValue s o F T f b k)) :
    ContinuousAt (fun k => ∫ x in Ioc 0 a, w x * kernelValue s o F T f b k x) p := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 b) hf.continuousOn
  have hM0 := (norm_nonneg _).trans (hM 0 ⟨le_rfl,hb⟩)
  let A := C*M*b
  let L := C*A+C*(A+(‖T p‖+1))
  let K := L*(‖(F p)⁻¹‖+1)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖w x‖*K)
      (Eventually.of_forall (fun k => hw.aestronglyMeasurable.fun_mul (cx k).aestronglyMeasurable))
  · filter_upwards [hCk,cT.norm.eventually_le_const (by linarith : ‖T p‖<‖T p‖+1),
        (cF.inv₀ hF).norm.eventually_le_const (by linarith : ‖(F p)⁻¹‖<‖(F p)⁻¹‖+1)] with k hk hTk hFk
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    have hx0 : 0 ≤ x := (show x∈Ioc 0 a from hx).1.le
    have hxb : x≤b := hx.2.trans hab
    have hs (y : ℝ) (hy : y∈Icc 0 b) : ‖s k y*f y‖≤C*M := by
      rw [norm_mul]; exact mul_le_mul (hk y hy).1 (hM y hy) (norm_nonneg _) hC
    have ho (y : ℝ) (hy : y∈Icc 0 b) : ‖o k y*f y‖≤C*M := by
      rw [norm_mul]; exact mul_le_mul (hk y hy).2 (hM y hy) (norm_nonneg _) hC
    have h₁ := primitive_norm (le_refl (0:ℝ)) hx0 hxb (mul_nonneg hC hM0) hs
    have h₂ := primitive_norm hx0 hxb (le_refl b) (mul_nonneg hC hM0) ho
    change ‖w x * kernelValue s o F T f b k x‖ ≤ _
    rw [norm_mul]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖(o k x*(∫ y in (0:ℝ)..x,s k y*f y)+s k x*((∫ y in x..b,o k y*f y)+T k))/F k‖ ≤ K
    rw [div_eq_mul_inv,norm_mul]
    apply mul_le_mul _ hFk (norm_nonneg _) (by dsimp [L,A]; positivity)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (hk x ⟨hx0,hxb⟩).2 h₁ (norm_nonneg _) hC)
      (mul_le_mul (hk x ⟨hx0,hxb⟩).1 ((norm_add_le _ _).trans (add_le_add h₂ hTk)) (norm_nonneg _) hC)
  · exact hw.norm.mul_const K
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    have hx0 : 0 ≤ x := (show x∈Ioc 0 a from hx).1.le
    have hxb : x≤b := hx.2.trans hab
    have h₁ := primitive_cont le_rfl hx0 hxb hf sx cs (hCk.mono (fun _ hk y hy => (hk y hy).1))
    have h₂ := primitive_cont hx0 hxb le_rfl hf ox co (hCk.mono (fun _ hk y hy => (hk y hy).2))
    exact (continuousAt_const.mul ((((co x).mul h₁).add ((cs x).mul (h₂.add cT))).div cF hF)).tendsto

private theorem outgoing_y_continuousAt {V : ℝ → ℝ} (n u : Column V) (b x : ℝ) (p : ℂ) :
    ContinuousAt (fun k => (outgoing n u b k).y x) p := by
  have hy (c : Column V) (t : ℝ) : ContinuousAt (fun k : ℂ => c.y (k^2) t) p :=
    ((c.ay t _).comp (analyticAt_id.pow 2)).continuousAt
  have hv : ContinuousAt (fun k : ℂ => n.v (k^2) b) p :=
    ((n.av b _).comp (analyticAt_id.pow 2)).continuousAt
  have hIp : ContinuousAt (fun k : ℂ => I*k) p := continuousAt_const.fun_mul continuousAt_id
  have hH : ContinuousAt (originSlope n b) p := (hIp.fun_mul (hy n b)).fun_sub hv
  exact ((wall_diff u b p).continuousAt.fun_mul (hy n x)).fun_add (hH.fun_mul (hy u x))

private theorem tail_continuousAt {p : ℂ} {c : ℂ} {h : ℝ} (hh : 0<h) (hp : 0≤p.im) :
    ContinuousAt (fun k : ℂ => c / ((h:ℂ)-I*k)) p := by
  have hden : (h:ℂ)-I*p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add, Complex.zero_re] at hre
    exact (add_pos_of_pos_of_nonneg hh hp).ne' hre
  have hlinear : ContinuousAt (fun k : ℂ => I*k) p :=
    (continuous_id.const_mul I).continuousAt
  have hsub : ContinuousAt (fun k : ℂ => (h:ℂ)-I*k) p :=
    (continuousAt_const (y:=(h:ℂ))).fun_sub hlinear
  exact ContinuousAt.div₀ (f:=fun _ : ℂ => c) (g:=fun k : ℂ => (h:ℂ)-I*k)
    continuousAt_const hsub hden

private theorem column_integral_continuousAt {V : ℝ → ℝ} (n u : Column V)
    {a b h C : ℝ} {f w : ℝ → ℂ} {p : ℂ} (hab : a ≤ b) (hb : 0 ≤ b)
    (hf : Continuous f) (hw : IntegrableOn w (Ioc 0 a)) (hh : 0 < h) (hp : 0 ≤ p.im)
    (hF : wall u b p ≠ 0) (hC : 0 ≤ C)
    (hCk : ∀ᶠ k in 𝓝 p, ∀ x ∈ Icc 0 b,
      ‖u.y (k^2) x‖ ≤ C ∧ ‖(outgoing n u b k).y x‖ ≤ C)
    (cx : ∀ k : ℂ, Continuous (kernelValue (fun t : ℂ => u.y (t^2))
      (fun t => (outgoing n u b t).y) (wall u b) (fun t => f b / ((h:ℂ)-I*t)) f b k)) :
    ContinuousAt (fun k : ℂ => ∫ x in Ioc 0 a, w x * kernelValue (fun t : ℂ => u.y (t^2))
      (fun t => (outgoing n u b t).y) (wall u b) (fun t => f b / ((h:ℂ)-I*t)) f b k x) p := by
  exact integral_kernel_continuous (s:=fun t : ℂ => u.y (t^2))
    (o:=fun t => (outgoing n u b t).y) (F:=wall u b) (T:=fun t => f b / ((h:ℂ)-I*t))
    (a:=a) (b:=b) (C:=C) (p:=p) (w:=w) (f:=f) hab hb hf hw hF (tail_continuousAt hh hp)
    (wall_diff u b p).continuousAt (fun x => ((u.ay x _).comp (analyticAt_id.pow 2)).continuousAt)
    (fun x => outgoing_y_continuousAt n u b x p)
    (fun k => u.cy _) (fun k => (outgoing n u b k).cy) hC hCk cx

set_option maxHeartbeats 1000000 in
theorem observed_continuousAt (B : Barrier) (q : ℝ) {f w : ℝ→ℂ} {h : ℝ} (hf : Continuous f)
    (hh : 0<h) (hw : IntegrableOn w (Ioc 0 B.a)) {p : ℂ} (hp : 0≤p.im) :
    ContinuousAt (observed B q f w h) p := by
  have hF : wall (B.regular q) (B.a+B.d) p ≠ 0 := by
    rw [B.full_wall]; exact B.jost_physical_ne_zero q hp
  obtain ⟨C,hC,hCk⟩ := local_bound B q p
  exact column_integral_continuousAt (B.greenBasis q) (B.regular q)
    (a:=B.a) (b:=B.a+B.d) (C:=C) (p:=p) (w:=w) (f:=f) (h:=h)
    (le_add_of_nonneg_right B.width_pos.le) (add_pos B.well_pos B.width_pos).le
    hf hw hh hp hF hC hCk (fun k => kernel_spatial_continuous B q k hf h)

theorem observed_boundary_continuous (B : Barrier) (q : ℝ) {f w : ℝ→ℂ} {h : ℝ} (hf : Continuous f)
    (hh : 0<h) (hw : IntegrableOn w (Ioc 0 B.a)) (upper : Bool) :
    Continuous (fun v : ℝ × ℝ => observed B q f w h (momentum upper v.1 v.2)) :=
  continuous_iff_continuousAt.mpr (fun v => (observed_continuousAt B q hf hh hw
    (momentum_im_nonneg upper v.1 v.2)).comp (f:=fun y : ℝ×ℝ => momentum upper y.1 y.2) (momentum_continuous upper).continuousAt)

/-- On the real energy axis, the weak jump vanishes on the entire negative
ray. On the positive ray one may integrate the pointwise Green jump before
or after taking its difference. -/
theorem observed_jump (B : Barrier) (q : ℝ) {f w : ℝ→ℂ} (hf : Continuous f)
    (hw : IntegrableOn w (Ioc 0 B.a)) (h E : ℝ) :
    (observed B q f w h (momentum true E 0)-observed B q f w h (momentum false E 0)) /
      (2*(Real.pi:ℂ)*I) = if E ≤ 0 then 0 else ∫ x in Ioc 0 B.a, w x *
      ((kernel B q (Real.sqrt E:ℂ) f h x-kernel B q (-(Real.sqrt E:ℂ)) f h x)/(2*(Real.pi:ℂ)*I)) := by
  by_cases hE : E≤0
  · simp [hE,momentum_at_nonpos true hE,momentum_at_nonpos false hE]
  · simp only [ite_eq_right hE,momentum_at_nonneg true (le_of_not_ge hE),momentum_at_nonneg false (le_of_not_ge hE),
      ite_true,Bool.false_eq_true,ite_false,observed]
    rw [← integral_sub (observed_integrable B q _ hf hw h) (observed_integrable B q _ hf hw h), ← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by ring

end ABCFormal.MovingBoundary
