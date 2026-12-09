import ABCFormal.PoschlSpectral
import ABCFormal.PoschlFullResidue
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Holomorphic momentum projection and high-energy control for the entire
exponentially capped preparation in a shallow physical energy contour. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Complex MeasureTheory
open scoped Topology Interval

def fullWaveProjection (g B : ℝ) (ψ : ℝ→ℝ) (p : ℂ) :=
  ∫ x : ℝ in Ioi (0:ℝ), rightJost g B p x*(ψ x:ℂ)

private theorem unif_plane {p : ℂ} (hp : -(1/2:ℝ)≤p.im) {x : ℝ} (hx : 0≤x) :
    ‖Complex.exp (I*p*x)‖ ≤ Real.exp x := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,one_mul,mul_zero,sub_zero,zero_sub]
  exact mul_le_of_le_one_left hx (by linarith)

theorem full_profile_bound {g : ℝ} (hg : 0≤g) (B : ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ p : ℂ, -(1/2:ℝ)≤p.im → ∀ x : ℝ, 0≤x →
      ‖rightJost g B p x‖ ≤ K*Real.exp x := by
  let r := wallArgument B 0
  obtain ⟨M,hM⟩ := major_bounded hg
  have hM0 := (by norm_num [major] : 0≤major g 0).trans (hM 0)
  have hr := wallArgument_mem B 0
  let K := M*(1-r)⁻¹
  have hK : 0≤K := mul_nonneg hM0 (inv_nonneg.mpr (sub_nonneg.mpr hr.2.le))
  refine ⟨K,hK,?_⟩
  intro p hp x hx
  have hw : ‖(wallArgument B x:ℂ)‖ ≤ r := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wallArgument_mem B x).1] using
      (wallArgument_strictAnti B).antitone hx
  have hh : ‖profile g p (wallArgument B x)‖ ≤ K := by
    apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hr.1.le hr.2).mul_left M)
    intro n
    rw [norm_mul,norm_pow]
    exact mul_le_mul ((coeff_bound_strip hg hp n).trans (hM n))
      (pow_le_pow_left₀ (norm_nonneg _) hw n) (by positivity) hM0
  rw [rightJost,norm_mul,mul_comm K]
  exact mul_le_mul (unif_plane hp hx) hh (norm_nonneg _) (Real.exp_pos _).le

/-- Absolute convergence of the true spatial projection, uniformly allowed
throughout the open Jost momentum strip. -/
theorem fullWave_integrable {g : ℝ} (hg : 0≤g) (B : ℝ) {ψ : ℝ→ℝ} (hψ : Continuous ψ)
    (hi : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0)) {p : ℂ} (hp : -(1/2:ℝ)<p.im) :
    IntegrableOn (fun x => rightJost g B p x*(ψ x:ℂ)) (Ioi 0) := by
  obtain ⟨K,_,hK⟩ := full_profile_bound hg B
  let a : upperHalfStrip := ⟨p,hp⟩
  have hdom : Continuous (fun x : ℝ => (a,x)) := continuous_const.prodMk continuous_id
  have H := (jost_joint_strip hg B).comp hdom
  change Continuous (fun x : ℝ => rightJost g B p x) at H
  apply (hi.const_mul K).mono' (H.mul (Complex.continuous_ofReal.comp hψ)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  change ‖rightJost g B p x*(ψ x:ℂ)‖ ≤ K*(Real.exp x*‖ψ x‖)
  rw [norm_mul,Complex.norm_real]
  exact (mul_le_mul_of_nonneg_right (hK p hp.le x hx.le) (norm_nonneg _)).trans_eq (mul_assoc ..)

private theorem ray_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ→E} (hf : IntegrableOn f (Ioi 0)) {L : ℝ} (hL : 0≤L) :
    (∫ x in Ioi (0:ℝ),f x) = (∫ x in (0:ℝ)..L,f x) + ∫ x in Ioi L,f x := by
  rw [intervalIntegral.integral_of_le hL, ←setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hf.mono_set (fun x hx => hx.1)) (hf.mono_set (Ioi_subset_Ioi hL)),Ioc_union_Ioi_eq_Ioi hL]

theorem fullWaveProjection_analytic {g : ℝ} (hg : 0≤g) (B : ℝ) {ψ : ℝ→ℝ} (hψ : Continuous ψ)
    (hi : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0)) {p : ℂ} (hp : -(1/2:ℝ)<p.im) :
    AnalyticAt ℂ (fullWaveProjection g B ψ) p := by
  obtain ⟨K,hK,hbound⟩ := full_profile_bound hg B
  let M := fun x : ℝ => K*(Real.exp x*‖ψ x‖)
  have hiM : IntegrableOn M (Ioi 0) := hi.const_mul K
  have hb (p : ℂ) (hp : p∈upperHalfStrip) {x : ℝ} (hx : 0≤x) :
      ‖rightJost g B p x*(ψ x:ℂ)‖≤M x := by
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_mul_of_nonneg_right (hbound p hp.le x hx) (norm_nonneg _)).trans_eq (mul_assoc ..)
  have hf (p : ℂ) (hp : p∈upperHalfStrip) := fullWave_integrable hg B hψ hi hp
  have htail : Tendsto (fun L => ∫ x in Ioi L, M x) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x:=∫ x in Ioi (0:ℝ),M x) |>.sub (intervalIntegral_tendsto_integral_Ioi 0 hiM tendsto_id)
    simp only [sub_self] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    exact sub_eq_iff_eq_add.mpr ((ray_split hiM hL).trans (add_comm ..))
  have hU : TendstoUniformlyOn (fun L => waveProjection g B L ψ) (fullWaveProjection g B ψ) atTop upperHalfStrip := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [htail.eventually (gt_mem_nhds hε),eventually_ge_atTop (0:ℝ)] with L hT hL z hz
    rw [dist_eq_norm,fullWaveProjection,waveProjection,ray_split (hf z hz) hL,add_sub_cancel_left]
    apply lt_of_le_of_lt _ hT
    apply (norm_integral_le_integral_norm _).trans
    exact integral_mono_ae ((hf z hz).mono_set (Ioi_subset_Ioi hL)).norm
      (hiM.mono_set (Ioi_subset_Ioi hL)) ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono (fun x hx => hb z hz (hL.trans hx.le)))
  have hO : IsOpen upperHalfStrip := isOpen_lt continuous_const Complex.continuous_im
  have hd := hU.tendstoLocallyUniformlyOn.differentiableOn
    ((eventually_ge_atTop (0:ℝ)).mono fun L hL z hz => (waveProjection_analytic hg B hL hψ hz).differentiableAt.differentiableWithinAt) hO
  exact hd.analyticAt (hO.mem_nhds hp)

/-- High-energy projection of the full capped state. Its spatial tail is
treated by the exact exponential integral of the outgoing plane wave. -/
theorem fullWaveProjection_high_of_inner {g B m : ℝ} (hg : 0≤g) (hB : 0≤B) (hm : 1<m)
    {ψ : ℝ→ℝ} (hc : Continuous ψ) {D : ℝ} (hD : 0≤D)
    (hinner : ∀ p : ℂ, -(1/4:ℝ)≤p.im → |p.re| *‖waveProjection g B B ψ p‖≤D)
    (hcap : ∀ x, B≤x → ψ x=ψ B*Real.exp (-m*(x-B))) :
    ∃ C : ℝ, 0≤C ∧ ∀ p : ℂ, -(1/4:ℝ)≤p.im → 1≤|p.re| →
      |p.re| *‖fullWaveProjection g B ψ p‖≤C := by
  obtain ⟨M,hM⟩ := outgoing_profile_tail hg (wallArgument_mem B 0).1.le (wallArgument_mem B 0).2
  let A : ℂ := (ψ B:ℂ)* (Real.exp (m*B):ℂ)
  let cap := fun x : ℝ => ‖A‖*max M 0*Real.exp ((1-m)*x)
  have hiC : IntegrableOn cap (Ioi B) := (integrableOn_exp_mul_Ioi (by linarith : 1-m<0) B).const_mul _
  have hC : 0≤∫ x in Ioi B, cap x := integral_nonneg (fun x => by dsimp [cap]; positivity)
  refine ⟨D+‖A‖+(∫ x in Ioi B,cap x),by positivity,?_⟩
  intro p hp hpr
  have hp' : -(1/2:ℝ)<p.im := by linarith
  let a := I*p-(m:ℂ)
  have are : a.re= -p.im-m := by simp [a]
  have aim : a.im=p.re := by simp [a]
  have a0 : a.re<0 := by rw [are];linarith
  have hapi := (integrableOn_exp_mul_complex_Ioi a0 B).const_mul A
  let plane := fun x : ℝ => A*Complex.exp (a*x)
  let f := fun x : ℝ => rightJost g B p x*(ψ x:ℂ)
  let err := fun x : ℝ => f x-plane x
  have heq (x : ℝ) (hx : B≤x) : f x=plane x*profile g p (wallArgument B x) := by
    dsimp [f,plane,rightJost,A,a]
    rw [hcap x hx,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_exp,Complex.ofReal_mul,
      Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sub]
    rw [show -(m:ℂ)*((x:ℂ)-(B:ℂ))= (m:ℂ)*B + (-(m:ℂ)*x) by ring,
      Complex.exp_add,show (I*p-(m:ℂ))*(x:ℂ) = I*p*x+ (-(m:ℂ)*x) by ring, Complex.exp_add]
    ring
  have hpN : |p.re|≤‖a‖ := aim ▸ Complex.abs_im_le_norm a
  have hane : a≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < |p.re|) hpN)
  have hplane : |p.re| *‖∫ x in Ioi B,plane x‖ ≤ ‖A‖ := by
    simp only [plane,integral_const_mul,integral_exp_mul_complex_Ioi a0,norm_mul,norm_div,norm_neg,Complex.norm_exp]
    have hE : Real.exp ((a*(B:ℂ)).re)≤1 := Real.exp_le_one_iff.mpr (by simpa using mul_nonpos_of_nonpos_of_nonneg a0.le hB)
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr hane)]
    calc
      _ ≤ ‖a‖*(‖A‖*1) := by gcongr
      _ = _ := by ring
  have herr (x : ℝ) (hx : B≤x) : |p.re| *‖err x‖≤cap x := by
    have hw : ‖(wallArgument B x:ℂ)‖ ≤ wallArgument B 0 := by
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wallArgument_mem B x).1] using
        (wallArgument_strictAnti B).antitone (hB.trans hx)
    have he : Real.exp ((a*(x:ℂ)).re)≤Real.exp ((1-m)*x) := by
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,are]
      exact mul_le_mul_of_nonneg_right (by linarith) (hB.trans hx)
    have hzero : err x=plane x*(profile g p (wallArgument B x)-1) := by unfold err;rw [heq x hx];ring
    rw [hzero,norm_mul]
    change |p.re| *(‖A*Complex.exp (a*x)‖*_ )≤_
    rw [norm_mul,Complex.norm_exp]
    calc
      _ = ‖A‖*(|p.re| * ‖profile g p (wallArgument B x)-1‖)*Real.exp ((a*(x:ℂ)).re) := by ring
      _ ≤ cap x := mul_le_mul (mul_le_mul_of_nonneg_left ((hM p _ hp'.le hw).trans (le_max_left ..)) (norm_nonneg _))
        he (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (le_max_right ..))
  have cf : Continuous f := by
    let b : upperHalfStrip := ⟨p,hp'⟩
    have H := (jost_joint_strip hg B).comp (show Continuous (fun x : ℝ => (b,x)) from continuous_const.prodMk continuous_id)
    change Continuous (fun x : ℝ => rightJost g B p x) at H
    exact H.mul (Complex.continuous_ofReal.comp hc)
  have cp : Continuous plane := by dsimp [plane];fun_prop
  have herrI : IntegrableOn err (Ioi B) := hiC.mono' (cf.sub cp).aestronglyMeasurable
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun x hx => (le_mul_of_one_le_left (norm_nonneg _) hpr).trans (herr x hx.le))
  have hfI : IntegrableOn f (Ioi B) := (hapi.add herrI).congr (by filter_upwards with x; change plane x+(f x-plane x)=f x;ring)
  have hdecomp : (∫ x in Ioi B,f x) = (∫ x in Ioi B,plane x)+(∫ x in Ioi B,err x) := by
    rw [←integral_add hapi herrI];apply integral_congr_ae;filter_upwards with x; change f x=plane x+(f x-plane x);ring
  have hsplit : fullWaveProjection g B ψ p=(∫ x in (0:ℝ)..B,f x)+(∫ x in Ioi B,f x) := by
    apply ray_split _ hB
    rw [←Ioc_union_Ioi_eq_Ioi hB,integrableOn_union]
    exact ⟨(cf.intervalIntegrable 0 B).1,hfI⟩
  have herrB : |p.re| *‖∫ x in Ioi B,err x‖≤∫ x in Ioi B,cap x := by
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)).trans
    rw [←integral_const_mul]
    exact integral_mono_ae (herrI.norm.const_mul _) hiC
      ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun x hx => herr x hx.le)
  rw [hsplit,hdecomp]
  have hb := mul_le_mul_of_nonneg_left (norm_add_le (∫ x in Ioi B,plane x) (∫ x in Ioi B,err x)) (abs_nonneg p.re)
  have hi := mul_le_mul_of_nonneg_left (norm_add_le (∫ x in (0:ℝ)..B,f x) ((∫ x in Ioi B,plane x)+(∫ x in Ioi B,err x))) (abs_nonneg p.re)
  have Hin := hinner p hp
  change |p.re| *‖∫ x in (0:ℝ)..B,f x‖≤D at Hin
  linarith only [Hin,hplane,herrB,hb,hi]

theorem fullWaveProjection_high {g B m : ℝ} (hg : 0≤g) (hB : 0≤B) (hm : 1<m)
    {ψ dψ : ℝ→ℝ} (hc : Continuous ψ) (hdc : Continuous dψ)
    (hd : ∀ x, 0≤x → HasDerivAt ψ (dψ x) x)
    (hcap : ∀ x, B≤x → ψ x=ψ B*Real.exp (-m*(x-B))) :
    ∃ C : ℝ, 0≤C ∧ ∀ p : ℂ, -(1/4:ℝ)≤p.im → 1≤|p.re| →
      |p.re| *‖fullWaveProjection g B ψ p‖≤C := by
  obtain ⟨D,hD,hinner⟩ := high_jost_projection_interval hg B hB hc (fun x hx => hd x hx.1) hdc
  exact fullWaveProjection_high_of_inner hg hB hm hc hD hinner hcap

end ABCFormal.PoschlSeries
