import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import ABCFormal.PoschlSelection
import ABCFormal.PoschlFourier
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! The first longitudinal zero of the limiting translated-cavity determinant.
The second scaling variable w=p log c stays finite as the cavity opens (c→∞).
The conjugate pair of outgoing waves gives a real limiting wavenumber. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Metric Complex ABCFormal.PoschlConfluence
open scoped Topology ComplexConjugate

def limitingWall (c : ℝ) (p : ℂ) : ℂ :=
  Complex.exp (2*I*p*(Real.log c:ℂ))*(Gamma (1-I*(-p))/Gamma (1-I*p))*besselFactor (1/c^2) p -
    besselFactor (1/c^2) (-p)

private theorem bTerm_bound {z : ℝ} {p : ℂ} (hp : ‖p‖ ≤ 1/2) (n : ℕ) :
    ‖besselTerm z p n‖ ≤ (2*|z|)^n := by
  induction n with
  | zero => simp [besselTerm]
  | succ n ih =>
    have h1 : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by norm_cast
    have hd := norm_sub_norm_le ((n:ℂ)+1) (I*p)
    rw [h1,norm_mul,norm_I,one_mul] at hd
    have h₂ : 1/2 ≤ ‖(n:ℂ)+1-I*p‖ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hden : (1:ℝ)/2 ≤ ((n:ℝ)+1)*‖(n:ℂ)+1-I*p‖ := h₂.trans
      (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
    rw [besselTerm,norm_div,norm_mul,norm_mul,h1,Complex.norm_real,Real.norm_eq_abs,
      div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hden),pow_succ]
    calc
      _ ≤ (2*|z|)^n*|z| := mul_le_mul_of_nonneg_right ih (abs_nonneg _)
      _ = ((2*|z|)^n*(2*|z|))*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

private theorem bFactor_error {z : ℝ} {p : ℂ} (hp : ‖p‖ ≤ 1/2) (hz : 2*|z| ≤ 1/2) :
    ‖besselFactor z p - 1‖ ≤ 4*|z| := by
  let b := besselTerm z p
  have hnn : 0 ≤ 2*|z| := by positivity
  have hsum := hasSum_geometric_of_lt_one hnn (by linarith : 2*|z| < 1)
  have hb : Summable b := Summable.of_norm_bounded hsum.summable (bTerm_bound hp)
  change ‖(∑' n : ℕ, b n)-1‖ ≤ _
  rw [hb.tsum_eq_zero_add,show b 0=1 from rfl,add_sub_cancel_left]
  have hmajor : HasSum (fun n : ℕ => (1/2:ℝ)^n*(2*|z|)) (4*|z|) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num : (1/2:ℝ) < 1)).mul_right (2*|z|) using 1
    norm_num
    ring
  apply tsum_of_norm_bounded hmajor
  exact fun n => (bTerm_bound hp (n+1)).trans (by rw [pow_succ];gcongr)

private theorem bFactor_diff {z : ℝ} (hz : 2*|z| < 1) :
    DifferentiableOn ℂ (besselFactor z) pDisk := by
  have ht (n : ℕ) : DifferentiableOn ℂ (fun p => besselTerm z p n) pDisk := by
    induction n with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      exact (ih.mul (differentiableOn_const _)).div
        ((differentiableOn_const _).mul ((differentiableOn_const _).sub
          ((differentiableOn_const _).mul differentiableOn_id)))
        (fun p hp => mul_ne_zero (by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)) (den_ne hp.le n))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (summable_geometric_of_lt_one (by positivity : 0≤2*|z|) hz) ht disk_open
    (fun n p hp => bTerm_bound hp.le n)

private theorem bFactor_conj (z : ℝ) (p : ℂ) :
    conj (besselFactor z p) = besselFactor z (-conj p) := by
  rw [besselFactor,Complex.conj_tsum,besselFactor]
  apply tsum_congr
  intro n
  induction n with
  | zero => simp [besselTerm]
  | succ n ih => simp only [besselTerm,map_div₀,map_mul,ih,map_natCast,map_add,map_sub,map_one,
      Complex.conj_ofReal,Complex.conj_I];ring

private def momentum (c : ℝ) (w : ℂ) := w/(Real.log c:ℂ)
private def wave (c : ℝ) (w : ℂ) :=
  Complex.exp (I*w)*Gamma (1+I*momentum c w)*besselFactor (1/c^2) (momentum c w)
private def standing (c : ℝ) (w : ℂ) := wave c w - wave c (-w)
private def limitWave (w : ℂ) := Complex.exp (I*w) - Complex.exp (I*(-w))

private theorem wave_conj (c : ℝ) (w : ℂ) : conj (wave c w) = wave c (-conj w) := by
  simp only [wave,momentum,map_mul,← Complex.exp_conj,← Complex.Gamma_conj,map_add,map_one,
    Complex.conj_I,map_div₀,Complex.conj_ofReal,bFactor_conj,neg_div,neg_mul, mul_neg]

private theorem standing_conj (c : ℝ) (w : ℂ) : conj (standing c w) = -standing c (conj w) := by
  simp only [standing,map_sub,wave_conj,map_neg,neg_neg,neg_sub]

private theorem gamma_diff_pos {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gamma s := by
  apply Complex.differentiableAt_Gamma
  intro n h
  rw [h,Complex.neg_re,Complex.natCast_re] at hs
  linarith [Nat.cast_nonneg (α:=ℝ) n]

private theorem small_z : Tendsto (fun c : ℝ => 1/c^2) atTop (𝓝 0) := by
  simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (n:=2) (by decide) : Tendsto (fun c:ℝ=>c^2) atTop atTop))

private theorem small_inverse_log : Tendsto (fun c : ℝ => ((Real.log c:ℂ))⁻¹) atTop (𝓝 0) := by
  simpa only [Complex.ofReal_inv,Complex.ofReal_zero,Function.comp_def] using
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)

private theorem wave_joint {ι : Type*} {l : Filter ι} {c : ι → ℝ} {W : ι → ℂ} {w : ℂ}
    (hc : Tendsto c l atTop) (hW : Tendsto W l (𝓝 w)) :
    Tendsto (fun i => wave (c i) (W i)) l (𝓝 (Complex.exp (I*w))) := by
  have hP : Tendsto (fun i => momentum (c i) (W i)) l (𝓝 0) := by
    simpa only [momentum,div_eq_mul_inv,mul_zero,Function.comp_def] using hW.mul (small_inverse_log.comp hc)
  have hZ : Tendsto (fun i => 1 / (c i)^2) l (𝓝 0) := by simpa only [Function.comp_def] using small_z.comp hc
  have hZ' : Tendsto (fun i => 2*|1/(c i)^2|) l (𝓝 0) := by simpa only [abs_zero,mul_zero] using hZ.abs.const_mul 2
  have hB : Tendsto (fun i => besselFactor (1/(c i)^2) (momentum (c i) (W i))) l (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ (by simpa using hZ.abs.const_mul 4)
    filter_upwards [hP.norm.eventually (gt_mem_nhds (by norm_num : ‖(0:ℂ)‖ < 1/2)),
      hZ'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hp hz
    simpa only [one_div,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (c i)))] using bFactor_error hp.le hz.le
  have harg := (hP.const_mul I).const_add 1
  simp only [mul_zero,add_zero] at harg
  have hG := (gamma_diff_pos (by norm_num : 0 < (1:ℂ).re)).continuousAt.tendsto.comp harg
  rw [Complex.Gamma_one] at hG
  simpa only [wave,mul_one,Function.comp_def] using
    (((Complex.continuous_exp.tendsto _).comp (hW.const_mul I)).mul hG).mul hB

private theorem standing_uniform : TendstoLocallyUniformly standing limitWave atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  have hW := (tendsto_snd : Tendsto Prod.snd (atTop ×ˢ 𝓝 x : Filter (ℝ × ℂ)) (𝓝 x))
  have hF := (wave_joint tendsto_fst hW).sub (wave_joint tendsto_fst hW.neg)
  have hL : Continuous limitWave := by unfold limitWave;fun_prop
  exact ((hL.continuousAt.tendsto.comp hW).prodMk_nhds hF).mono_right (nhds_le_uniformity _)

private def largeDisk : Set ℂ := ball 0 (2*Real.pi)

set_option maxHeartbeats 1000000 in
private theorem scaling_holo : ∀ᶠ c : ℝ in atTop, DifferentiableOn ℂ (standing c) largeDisk := by
  have hZ : Tendsto (fun c : ℝ => 2*|1/c^2|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using small_z.abs.const_mul 2
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (4*Real.pi),
    hZ.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with c hc hz
  have hl : 0 < Real.log c := by linarith [Real.pi_pos]
  have hP (z : ℂ) (h : z ∈ largeDisk) : ‖momentum c z‖ < 1/2 := by
    rw [momentum,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,div_lt_iff₀ hl]
    have hn : ‖z‖ < 2*Real.pi := by simpa [largeDisk,Metric.mem_ball] using h
    linarith
  have hwave (z : ℂ) (hz' : z ∈ largeDisk) : DifferentiableAt ℂ (wave c) z := by
    have hw := hP z hz'
    have hM : DifferentiableAt ℂ (momentum c) z := differentiableAt_id.div_const _
    have hg : 0 < (1+I*momentum c z).re := by
      simp only [Complex.add_re,Complex.one_re,Complex.I_mul_re]
      linarith [(Complex.im_le_norm (momentum c z))]
    have hA : DifferentiableAt ℂ (fun t => 1+I*momentum c t) z := (differentiableAt_const _).add ((differentiableAt_const _).mul hM)
    have hE : DifferentiableAt ℂ (fun t : ℂ => Complex.exp (I*t)) z := by fun_prop
    have hΓ : DifferentiableAt ℂ (fun t => Gamma (1+I*momentum c t)) z := by
      simpa only [Function.comp_def] using (gamma_diff_pos hg).comp z hA
    have hB : DifferentiableAt ℂ (fun t => besselFactor (1/c^2) (momentum c t)) z := by
      simpa only [Function.comp_def] using ((bFactor_diff hz).differentiableAt (disk_open.mem_nhds hw)).comp z hM
    simpa only [wave,Pi.mul_def] using! (hE.mul hΓ).mul hB
  intro z hz'
  have hn : -z ∈ largeDisk := by simpa [largeDisk,Metric.mem_ball] using hz'
  exact ((hwave z hz').sub ((hwave (-z) hn).comp z differentiableAt_id.neg)).differentiableWithinAt

private theorem limit_derivative (w : ℂ) : HasDerivAt limitWave
    (Complex.exp (I*w)*I - Complex.exp (I*(-w))*(-I)) w := by
  unfold limitWave
  simpa only [mul_one,mul_neg,Pi.sub_def,Pi.neg_def,id_def] using! (((hasDerivAt_id w).const_mul I).cexp.sub
    (((hasDerivAt_id w).neg.const_mul I).cexp))

private theorem select_at {a : ℝ} (ha : (a:ℂ) ∈ largeDisk) (hf : limitWave a=0)
    (hd : deriv limitWave (a:ℂ)≠0) :
    ∃ r : ℝ, 0 < r ∧ ∃ W : ℝ→ℝ, Tendsto W atTop (𝓝 a) ∧ ∀ᶠ c : ℝ in atTop,
      (W c:ℂ)∈closedBall (a:ℂ) r ∧ standing c (W c)=0 ∧ deriv (standing c) (W c:ℂ)≠0 ∧
      ∀ z∈closedBall (a:ℂ) r, standing c z=0 → z=(W c:ℂ) := by
  obtain ⟨r,hr,_,v,hv,hz⟩ := select_simple_of_locally_uniform isOpen_ball ha
    (standing_uniform.tendstoLocallyUniformlyOn) scaling_holo hf hd
  refine ⟨r,hr,fun c => (v c).re, (Complex.continuous_re.tendsto _).comp hv,?_⟩
  filter_upwards [hz] with c h
  have hmem : conj (v c) ∈ closedBall (a:ℂ) r := by
    change dist (conj (v c)) (a:ℂ) ≤ r
    rw [Complex.dist_conj_comm,Complex.conj_ofReal];exact h.1
  have hzconj : standing c (conj (v c))=0 := by
    have hcon := standing_conj c (v c)
    rw [h.2.1,map_zero] at hcon
    exact neg_eq_zero.mp hcon.symm
  have heq := Complex.conj_eq_iff_re.mp (h.2.2.2 _ hmem hzconj)
  simpa only [heq] using h

private theorem standing_wall (c : ℝ) (hc : 1 < c) (w : ℂ)
    (hp : ‖momentum c w‖ < 1/2) :
    standing c w = (Complex.exp (I*(-w))*Gamma (1-I*momentum c w))*limitingWall c (momentum c w) := by
  have hlog := Real.log_pos hc
  have hℓ := Complex.ofReal_ne_zero.mpr hlog.ne'
  have hp' : 0 < (1-I*momentum c w).re := by
    simp only [Complex.sub_re,Complex.one_re,Complex.I_mul_re]
    linarith [neg_abs_le (momentum c w).im,(Complex.abs_im_le_norm (momentum c w))]
  have hz := Gamma_ne_zero_of_re_pos hp'
  have he : Complex.exp (I*(-w))*Complex.exp (2*I*momentum c w*(Real.log c:ℂ)) = Complex.exp (I*w) := by
    rw [← Complex.exp_add]
    congr 1
    unfold momentum
    field_simp [hℓ]
    ring
  have hn : momentum c (-w) = -momentum c w := neg_div _ _
  unfold standing wave limitingWall
  rw [hn, show 1-I*(-momentum c w)=1+I*momentum c w by ring]
  have ha : 1+I*(-momentum c w) = 1-I*momentum c w := by ring
  rw [ha]
  rw [← he]
  field_simp [hz]

private theorem gamma_arg_pos {p : ℂ} (hp : ‖p‖ < 1/2) : 0 < (1-I*p).re := by
  rw [Complex.sub_re,Complex.one_re,Complex.I_mul_re]
  linarith [neg_abs_le p.im,Complex.abs_im_le_norm p]

theorem limitingWall_differentiable {c : ℝ} (hz : 2*|1/c^2| < 1) {p : ℂ} (hp : ‖p‖ < 1/2) :
    DifferentiableAt ℂ (limitingWall c) p := by
  have hm : ‖-p‖ < 1/2 := by simpa only [norm_neg]
  have hΓ (z : ℂ) (h : ‖z‖ < 1/2) : DifferentiableAt ℂ (fun t : ℂ => Gamma (1-I*t)) z :=
    (gamma_diff_pos (gamma_arg_pos h)).comp z (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => 1-I*t) z)
  have hb (z : ℂ) (h : ‖z‖ < 1/2) := (bFactor_diff hz).differentiableAt (disk_open.mem_nhds h)
  have he : DifferentiableAt ℂ (fun k : ℂ => Complex.exp (2*I*k*(Real.log c:ℂ))) p := by fun_prop
  exact ((he.mul (((hΓ (-p) hm).comp p differentiableAt_id.neg).div (hΓ p hp)
    (Gamma_ne_zero_of_re_pos (gamma_arg_pos hp)))).mul (hb p hp)).sub
    ((hb (-p) hm).comp p differentiableAt_id.neg)

set_option maxHeartbeats 1000000 in
private theorem wall_simple {c : ℝ} {w : ℂ} (hc : 1 < c) (hz : 2*|1/c^2| < 1)
    (hp : ‖momentum c w‖ < 1/2) (hs : standing c w=0) (hd : deriv (standing c) w≠0) :
    limitingWall c (momentum c w)=0 ∧ deriv (limitingWall c) (momentum c w)≠0 := by
  have hm := (hasDerivAt_id w).div_const ((Real.log c):ℂ)
  have hG : DifferentiableAt ℂ (fun t : ℂ => Complex.exp (I*(-t))*Gamma (1-I*momentum c t)) w := by
    have h₁ : DifferentiableAt ℂ (fun t : ℂ => Complex.exp (I*(-t))) w := by fun_prop
    have h₂ : DifferentiableAt ℂ (fun t : ℂ => 1-I*momentum c t) w :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul hm.differentiableAt)
    have hΓ : DifferentiableAt ℂ (fun t => Gamma (1-I*momentum c t)) w := by
      simpa only [Function.comp_def] using (gamma_diff_pos (gamma_arg_pos hp)).comp w h₂
    simpa only [Pi.mul_def] using! h₁.mul hΓ
  have hwall := standing_wall c hc w hp
  rw [hs] at hwall
  have h0 := (mul_eq_zero.mp hwall.symm).resolve_left
    (mul_ne_zero (Complex.exp_ne_zero _) (Gamma_ne_zero_of_re_pos (gamma_arg_pos hp)))
  refine ⟨h0,?_⟩
  intro hbad
  have hT := hG.hasDerivAt.mul ((limitingWall_differentiable hz hp).hasDerivAt.comp w hm)
  have haux : ∀ᶠ t in 𝓝 w, ‖momentum c t‖ < 1/2 :=
    (hm.continuousAt.norm.tendsto.eventually (gt_mem_nhds hp))
  have hS := hT.congr_of_eventuallyEq (haux.mono (fun t h => standing_wall c hc t h))
  have hₛ := hS.deriv
  simp only [Function.comp_apply] at hₛ
  unfold momentum at h0 hbad
  apply hd
  simpa only [momentum,hbad,h0,zero_mul,mul_zero,zero_add] using hₛ

private theorem standing_real_branch :
    ∃ r : ℝ, 0 < r ∧ ∃ W : ℝ→ℝ, Tendsto W atTop (𝓝 Real.pi) ∧ ∀ᶠ c : ℝ in atTop,
      (W c:ℂ)∈closedBall (Real.pi:ℂ) r ∧ standing c (W c)=0 ∧ deriv (standing c) (W c:ℂ)≠0 ∧
      ∀ z∈closedBall (Real.pi:ℂ) r, standing c z=0 → z=(W c:ℂ) := by
  have hπ : (Real.pi:ℂ) ∈ largeDisk := by simpa only [largeDisk,Metric.mem_ball,dist_zero_right,Complex.norm_of_nonneg Real.pi_pos.le] using (by linarith [Real.pi_pos] : Real.pi<2*Real.pi)
  have he : Complex.exp (I*(Real.pi:ℂ)) = -1 := by rw [mul_comm,Complex.exp_pi_mul_I]
  have hm : Complex.exp (I*(-(Real.pi:ℂ))) = -1 := by rw [mul_neg,Complex.exp_neg,he];norm_num
  apply select_at hπ (by rw [limitWave,he,hm,sub_self])
  rw [(limit_derivative _).deriv,he,hm]
  intro h
  have hh := congrArg Complex.im h
  norm_num [Complex.mul_im] at hh

private theorem standing_zero_separated :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ c : ℝ in atTop, deriv (standing c) 0 ≠ 0 ∧
      ∀ z ∈ closedBall (0:ℂ) r, standing c z=0 → z=0 := by
  have h0 : (0:ℂ) ∈ largeDisk := mem_ball_self (by positivity)
  have hv : limitWave (0:ℂ) = 0 := by simp [limitWave]
  have hd : deriv limitWave (0:ℂ) ≠ 0 := by
    rw [(limit_derivative _).deriv]
    intro h
    have hh := congrArg Complex.im h
    norm_num at hh
  obtain ⟨r,hr,W,_,hW⟩ := select_at (a:=0) (by simpa using h0) (by simpa using hv) (by simpa using hd)
  refine ⟨r,hr,?_⟩
  filter_upwards [hW] with c hc
  simp only [Complex.ofReal_zero] at hc
  have heq : (0:ℂ) = (W c:ℂ) := hc.2.2.2 _ (mem_closedBall_self hr.le) (by simp [standing])
  simpa only [← heq] using And.intro hc.2.2.1 hc.2.2.2

private theorem limit_nonzero {x : ℝ} (hx : 0<x) (hHi : x<2*Real.pi) (hn : x≠Real.pi) :
    limitWave (x:ℂ) ≠ 0 := by
  have hsin : Real.sin x ≠ 0 := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact (Real.sin_pos_of_pos_of_lt_pi hx h).ne'
    · have hp := Real.sin_pos_of_pos_of_lt_pi (show 0<x-Real.pi by linarith)
        (show x-Real.pi<Real.pi by linarith)
      rw [Real.sin_sub_pi] at hp
      linarith
  intro he
  have hh := congrArg Complex.im he
  simp only [limitWave,Complex.sub_im,mul_comm I, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg,Complex.zero_im] at hh
  exact hsin (by linarith)

private theorem separated_on_compact {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ x∈K, limitWave (x:ℂ)≠0) :
    ∀ᶠ c : ℝ in atTop, ∀ x ∈ K, standing c (x:ℂ) ≠ 0 := by
  by_cases hne : K.Nonempty
  · have hC : Continuous (fun x : ℝ => ‖limitWave (x:ℂ)‖) := by unfold limitWave;fun_prop
    obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hne hC.continuousOn
    have hA := norm_pos_iff.mpr (h a ha)
    have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (hK.image Complex.continuous_ofReal)).mp standing_uniform.tendstoLocallyUniformlyOn
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU _ hA] with c hc
    intro x hx he
    have hh := hc (x:ℂ) ⟨x,hx,rfl⟩
    rw [he,dist_zero_right] at hh
    exact (not_lt_of_ge (hmin hx)) hh
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private theorem unique_first_standing {r : ℝ} (hr : 0<r) {W : ℝ→ℝ}
    (hW : ∀ᶠ c : ℝ in atTop,
      ∀ z∈closedBall (Real.pi:ℂ) r, standing c z=0 → z=(W c:ℂ)) :
    ∀ᶠ c : ℝ in atTop, deriv (standing c) 0≠0 ∧
      ∀ x : ℝ, 0<x → x≤3*Real.pi/2 → standing c (x:ℂ)=0 → x=W c := by
  obtain ⟨r₀,hr₀,h0⟩ := standing_zero_separated
  let K := Icc r₀ (3*Real.pi/2) ∩ (Ioo (Real.pi-r) (Real.pi+r))ᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  have hn (x : ℝ) (hx : x ∈ K) : limitWave (x:ℂ) ≠ 0 :=
    limit_nonzero (hr₀.trans_le hx.1.1) (by linarith [hx.1.2,Real.pi_pos])
      (fun h => hx.2 (by rw [h]; constructor <;> linarith))
  filter_upwards [hW,h0,separated_on_compact hK hn] with c hπ hzero hsep
  refine ⟨hzero.1,?_⟩
  intro x hx hhi hroot
  by_cases hsmall : x ≤ r₀
  · have hm : (x:ℂ)∈closedBall (0:ℂ) r₀ := by
      simpa only [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg hx.le] using hsmall
    have he := hzero.2 _ hm hroot
    exact False.elim ((Complex.ofReal_ne_zero.mpr hx.ne') he)
  by_cases hnear : x∈Ioo (Real.pi-r) (Real.pi+r)
  · have hm : (x:ℂ)∈closedBall (Real.pi:ℂ) r := by
      rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith [hnear.1,hnear.2]
    exact Complex.ofReal_injective (hπ _ hm hroot)
  · exact False.elim (hsep x ⟨⟨le_of_not_ge hsmall,hhi⟩,hnear⟩ hroot)

/-- The branch is the first positive real limiting mode. There is exactly
one positive real secular zero below 3π/(2 log c) for all sufficiently
large c. The always-present zero at p=0 is simple as a secular zero. -/
theorem exists_first_limiting_mode :
    ∃ P : ℝ → ℝ, Tendsto (fun c => P c * Real.log c) atTop (𝓝 Real.pi) ∧
      ∀ᶠ c : ℝ in atTop, 0 < P c ∧ P c < 1/2 ∧ P c < 3*Real.pi/(2*Real.log c) ∧
        limitingWall c (P c)=0 ∧ deriv (limitingWall c) (P c:ℂ)≠0 ∧
        deriv (limitingWall c) 0≠0 ∧
        ∀ t : ℝ, 0<t → t≤3*Real.pi/(2*Real.log c) → limitingWall c (t:ℂ)=0 → t=P c := by
  obtain ⟨r,hr,W,hW,hw⟩ := standing_real_branch
  let P := fun c => W c/Real.log c
  have hP : Tendsto P atTop (𝓝 0) := hW.div_atTop Real.tendsto_log_atTop
  have hZ : Tendsto (fun c : ℝ => 2*|1/c^2|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using small_z.abs.const_mul 2
  refine ⟨P,?_,?_⟩
  · apply hW.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with c hc
    exact (div_mul_cancel₀ _ (Real.log_pos hc).ne').symm
  have hSep := unique_first_standing hr (hw.mono fun _ h => h.2.2.2)
  filter_upwards [hw,hSep,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop (3*Real.pi),
    hP.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),hW.eventually (lt_mem_nhds Real.pi_pos),
    hW.eventually (gt_mem_nhds (by linarith [Real.pi_pos] : Real.pi<3*Real.pi/2)),
    hZ.eventually (gt_mem_nhds zero_lt_one)] with c hh hSep hc hlong hp hW₀ hW' hz
  have hlog := Real.log_pos hc
  have hz₀ : ‖momentum c 0‖ < 1/2 := by simp [momentum]
  have hd₀ := (wall_simple hc hz hz₀ (by simp [standing]) hSep.1).2
  simp only [momentum,zero_div] at hd₀
  have hi : momentum c (W c:ℂ) = (P c:ℂ) := by simp only [P,momentum,Complex.ofReal_div]
  have hP₀ : 0 < P c := div_pos hW₀ hlog
  have hpn : ‖momentum c (W c:ℂ)‖ < 1/2 := by rw [hi,Complex.norm_of_nonneg hP₀.le];exact hp
  obtain ⟨hroot,hderiv⟩ := wall_simple hc hz hpn hh.2.1 hh.2.2.1
  rw [hi] at hroot hderiv
  have hbound : P c < 3*Real.pi/(2*Real.log c) := by
    rw [show 3*Real.pi/(2*Real.log c) = (3*Real.pi/2)/Real.log c by ring]
    exact div_lt_div_of_pos_right hW' hlog
  refine ⟨hP₀,hp,hbound,hroot,hderiv,hd₀,?_⟩
  intro t ht hcut hzero
  have hcut' := (le_div_iff₀ (mul_pos (by norm_num) hlog)).mp hcut
  have hk : t < 1/2 := by
    apply lt_of_le_of_lt hcut
    rw [div_lt_iff₀ (mul_pos (by norm_num : 0<(2:ℝ)) hlog)]
    linarith
  let x := t*Real.log c
  have ht' : momentum c (x:ℂ)=(t:ℂ) := by
    simp [momentum,x,Complex.ofReal_mul,Complex.ofReal_ne_zero.mpr hlog.ne']
  have hpn' : ‖momentum c (x:ℂ)‖ < 1/2 := by rw [ht',Complex.norm_of_nonneg ht.le];exact hk
  have he := standing_wall c hc (x:ℂ) hpn'
  rw [ht',hzero,mul_zero] at he
  have heq := hSep.2 x (mul_pos ht hlog) (by dsimp [x];linarith) he
  exact (eq_div_iff hlog.ne').mpr heq

/-- The Gamma phase and Bessel correction move the first standing-wave zero
by at most a fixed multiple of its physical wavenumber. -/
theorem first_mode_phase_error {P : ℝ → ℝ}
    (hW : Tendsto (fun c => P c*Real.log c) atTop (𝓝 Real.pi))
    (hP : ∀ᶠ c : ℝ in atTop, 0<P c ∧ P c<1/2 ∧ limitingWall c (P c)=0) :
    ∃ A : ℝ, 0<A ∧ ∀ᶠ c : ℝ in atTop, P c*Real.log c ≤ Real.pi + A*P c := by
  have hsmall : Tendsto P atTop (𝓝 0) := by
    apply (hW.div_atTop Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with c hc
    exact mul_div_cancel_right₀ _ (Real.log_pos hc).ne'
  have harg : Tendsto (fun c => 1+I*(P c:ℂ)) atTop (𝓝 1) := by
    simpa only [Complex.ofReal_zero,mul_zero,add_zero,Function.comp_def] using
      (((Complex.continuous_ofReal.tendsto 0).comp hsmall).const_mul I).const_add 1
  obtain ⟨K,hK⟩ := (gamma_diff_pos (by norm_num : 0<(1:ℂ).re)).isBigO_sub.bound
  have hΓ := harg.eventually hK
  let M := 2*|K|+4
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨Real.pi*M, mul_pos Real.pi_pos hM,?_⟩
  filter_upwards [hP,hΓ,eventually_gt_atTop (2:ℝ),
    hW.eventually (lt_mem_nhds (by linarith [Real.two_le_pi] : 1<Real.pi)),
    hW.eventually (gt_mem_nhds (by linarith [Real.pi_pos] : Real.pi<Real.pi+Real.pi/2))] with c hp hγ hc hbig hnear
  let w := P c*Real.log c
  have hc' : 1<c := by linarith
  have hlog := Real.log_pos hc'
  have hpos := hp.1
  have hqq : 0<c^2 := sq_pos_of_pos (by linarith)
  have hz : 0<1/c^2 := one_div_pos.mpr hqq
  have hz₁ : 4*|1/c^2|≤1 := by
    rw [abs_of_pos hz, mul_one_div,div_le_one hqq]
    nlinarith [sq_nonneg (c-2)]
  have hlogle : Real.log c≤c^2 := by
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0<c),sq_nonneg (c-1)]
  have hzP : |1/c^2| ≤ P c := by
    rw [abs_of_pos hz,div_le_iff₀ hqq]
    linarith [mul_le_mul_of_nonneg_left hlogle hpos.le]
  have hmom : momentum c (w:ℂ)=(P c:ℂ) := by
    simp [momentum,w,Complex.ofReal_mul,Complex.ofReal_ne_zero.mpr hlog.ne']
  have hnorm : ‖(P c:ℂ)‖=P c := Complex.norm_of_nonneg hpos.le
  have hbn := bFactor_error (p:=(P c:ℂ)) (z:=1/c^2) (by rw [hnorm];exact hp.2.1.le) (by linarith)
  let B := besselFactor (1/c^2) (P c)
  let G := Gamma (1+I*(P c:ℂ))
  have hB : ‖B-1‖≤4*|1/c^2| := hbn
  have hB' : ‖B‖≤2 := by
    have ht := norm_sub_norm_le B (1:ℂ)
    rw [norm_one] at ht
    linarith
  have hG : ‖G-1‖ ≤ |K| *P c := by
    simp only [Gamma_one,add_sub_cancel_left,norm_mul,norm_I,one_mul,hnorm] at hγ
    exact hγ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hpos.le)
  have hprod : ‖G*B-1‖≤M*P c := calc
    _ = ‖(G-1)*B+(B-1)‖ := by congr 1;ring
    _ ≤ ‖(G-1)*B‖+‖B-1‖ := norm_add_le _ _
    _ ≤ (|K| *P c)*2+4*|1/c^2| := by rw [norm_mul];gcongr
    _ ≤ M*P c := by dsimp [M];nlinarith
  have he := standing_wall c hc' (w:ℂ) (by rw [hmom,hnorm];exact hp.2.1)
  rw [hmom,hp.2.2,mul_zero] at he
  have hreal := wave_conj c (w:ℂ)
  simp only [Complex.conj_ofReal] at hreal
  have he' := sub_eq_zero.mp he
  have hzIm := congrArg Complex.im (he'.trans hreal.symm)
  simp only [Complex.conj_im] at hzIm
  have hIm : (wave c (w:ℂ)).im=0 := by linarith
  have hE : ‖Complex.exp (I*(w:ℂ))‖=1 := by simp [Complex.norm_exp]
  have hsin : |Real.sin w| ≤ M*P c := calc
    _ = |(Complex.exp (I*(w:ℂ)) - wave c (w:ℂ)).im| := by
      rw [Complex.sub_im,hIm,sub_zero,mul_comm I,Complex.exp_ofReal_mul_I_im]
    _ ≤ ‖Complex.exp (I*(w:ℂ))-wave c (w:ℂ)‖ := Complex.abs_im_le_norm _
    _ = ‖G*B-1‖ := by
      rw [norm_sub_rev,wave,hmom,show Complex.exp (I*(w:ℂ))*Gamma (1+I*(P c:ℂ))*
          besselFactor (1/c^2) (P c) - Complex.exp (I*(w:ℂ)) =
          Complex.exp (I*(w:ℂ))*(G*B-1) by dsimp [G,B];ring,norm_mul,hE,one_mul]
    _ ≤ _ := hprod
  change w ≤ _
  by_cases hw : w ≤ Real.pi
  · exact hw.trans (le_add_of_nonneg_right (by positivity))
  have hs := Real.mul_le_sin (x:=w-Real.pi) (by linarith) (by dsimp [w];linarith)
  rw [Real.sin_sub_pi] at hs
  have hbound := hs.trans ((show -Real.sin w ≤ |Real.sin w| by linarith [neg_abs_le (Real.sin w)]).trans hsin)
  have hbound' : (2*(w-Real.pi))/Real.pi ≤ M*P c := by convert hbound using 1; ring
  have hmul := (div_le_iff₀ Real.pi_pos).mp hbound'
  nlinarith [mul_nonneg (mul_nonneg hM.le hpos.le) Real.pi_pos.le]

end ABCFormal.PoschlSeries
