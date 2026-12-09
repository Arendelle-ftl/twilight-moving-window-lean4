import ABCFormal.PoschlCrestLimit
import ABCFormal.CrestPhaseAverage
import ABCFormal.PoschlFourier

/-! Locally near the physical low-energy momenta, normalize the actual
Dirichlet Jost determinant by a nonvanishing explicit holomorphic factor.
Its moving-momentum limit is the Bessel secular equation. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace ABCFormal.PoschlSeries

theorem crestValue_gamma {P : ℝ → ℂ} {p : ℂ} (hp : ‖p‖<1/2) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun q => crestValueScaled q (P q)) atTop (𝓝 (Gamma (1-I*p))) := by
  apply (crest_average_normalized_phase hp hP).congr
  intro q
  unfold crestAverage normalizedPhase crestValueScaled
  rw [crest_profile_sum,← tsum_mul_left]
  congr 1
  exact tsum_congr fun n => by ring

theorem crestMoment_gamma {P : ℝ → ℂ} {p : ℂ} (hp : ‖p‖<1/2) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun q => crestMomentScaled q (P q)) atTop (𝓝 (Gamma (1-I*p))) := by
  apply (crest_average_normalized_moment hp hP).congr
  intro q
  let v := (q:ℂ)^(-(I*P q))
  have ht (n : ℕ) : (crestWeight q n:ℂ)*((((n:ℝ)/q:ℝ):ℂ)*normalizedPhase P q n) =
      v/(q:ℂ)*term 1 (q^2) (P q) (1/2) n := by
    simp only [term,normalizedPhase,v,coeff_phase,crestWeight,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat,pow_one]
    ring
  unfold crestAverage crestMomentScaled
  simp only [ht,tsum_mul_left]
  change (v/(q:ℂ)*moment 1 (q^2) (P q) (1/2))/(realProfile (q^2) (1/2):ℂ) = _
  ring

theorem crestSlope_gamma {P : ℝ → ℂ} {p : ℂ} (hp : ‖p‖<1/2) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun q => crestSlopeScaled q (P q)) atTop (𝓝 (-Gamma (1-I*p))) := by
  have hi : Tendsto (fun q:ℝ => ((q:ℂ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  simpa [crestSlopeScaled,div_eq_mul_inv] using
    ((((hP.const_mul I).mul hi).mul (crestValue_gamma hp hP)).sub (crestMoment_gamma hp hP))

def finiteWall (c q : ℝ) (p : ℂ) : ℂ :=
  (2*I*p)*rightJost (q^2) (Real.log (c*q)) p 0 /
    ((q:ℂ)*(realProfile (q^2) (1/2):ℂ)^2*Complex.exp (2*I*p*(Real.log q:ℂ)))

def secularLimit (c : ℝ) (p : ℂ) : ℂ :=
    let G := Gamma (1-I*p)
    let Gm := Gamma (1-I*(-p))
    2*G^2*(Complex.exp (2*I*p*(Real.log c:ℂ))*(Gm/G)*
      ABCFormal.PoschlConfluence.besselFactor (1/c^2) p-
      ABCFormal.PoschlConfluence.besselFactor (1/c^2) (-p))

theorem finiteWall_zero {c q : ℝ} (hq : 0<q) {p : ℂ} (hp : p≠0) :
    finiteWall c q p=0 ↔ rightJost (q^2) (Real.log (c*q)) p 0=0 := by
  have hq₀ := Complex.ofReal_ne_zero.mpr hq.ne'
  have hn := crest_norm_ne q
  have hc : realProfile (q^2) (2:ℝ)⁻¹≠0 := by simpa using hn
  simp [finiteWall,hq₀,hc,Complex.exp_ne_zero,hp,Complex.I_ne_zero]

theorem finiteWall_analytic (c q : ℝ) {p : ℂ} (hp : ‖p‖<1/2) : AnalyticAt ℂ (finiteWall c q) p := by
  by_cases hq : q=0
  · subst q
    apply AnalyticAt.congr (analyticAt_const (v:=(0:ℂ)))
    exact Eventually.of_forall (fun z => by simp [finiteWall])
  · apply AnalyticAt.div ((analyticAt_const.mul analyticAt_id).mul (rightJost_analytic_at (sq_nonneg q) _ _ hp))
      (analyticAt_const.mul ((Complex.differentiable_exp.analyticAt _).comp
        ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)))
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hq) (pow_ne_zero _ (crest_norm_ne q)))
      (Complex.exp_ne_zero _)

theorem finiteWall_factor {q c : ℝ} (hq : 0<q) {p : ℂ} (hp : ‖p‖≤1/2)
    (ha : crestValueScaled q p≠0) (hd : crestSlopeScaled q p≠0) :
    finiteWall c q p = -2*crestValueScaled q p*crestSlopeScaled q p*reducedWall (q^2) (Real.log (c*q)) p := by
  let B := Real.log (c*q)
  let Z := (realProfile (q^2) (1/2):ℂ)
  let v := Complex.exp (I*p*((B:ℂ)+(Real.log q:ℂ)))*Z
  have hv : v≠0 := mul_ne_zero (Complex.exp_ne_zero _) (crest_norm_ne q)
  have hq₀ := Complex.ofReal_ne_zero.mpr hq.ne'
  have hu := crest_unscale q B hq p
  have hC : crestConnection (q^2) B p p = -2*(q:ℂ)*v^2*crestValueScaled q p*crestSlopeScaled q p := by
    unfold crestConnection; rw [hu.1,hu.2]; ring
  have hC₀ : crestConnection (q^2) B p p ≠ 0 := by
    rw [hC]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq₀) (pow_ne_zero _ hv)) ha) hd
  have h := normalized_determinant (sq_nonneg q) hp B hC₀
  change _ = reducedWall (q^2) B p at h
  have hh := (div_eq_iff hC₀).mp h
  rw [hC] at hh
  have hv' : v^2 = Complex.exp (2*I*p*B)*Complex.exp (2*I*p*(Real.log q:ℂ))*Z^2 := by
    unfold v
    rw [mul_pow,pow_two (Complex.exp _),← Complex.exp_add,← Complex.exp_add]
    congr 2
    ring
  rw [hv'] at hh
  change (2*I*p)*rightJost (q^2) B p 0/((q:ℂ)*Z^2*Complex.exp (2*I*p*(Real.log q:ℂ))) = _
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero hq₀ (pow_ne_zero _ (crest_norm_ne q))) (Complex.exp_ne_zero _))).2
  apply mul_right_cancel₀ (Complex.exp_ne_zero (2*I*p*B))
  linear_combination hh

theorem physical_wall_path_limit {c : ℝ} (hc : 0<c) {P : ℝ → ℂ} {p : ℂ} (hp : ‖p‖<1/2)
    (hP : Tendsto P atTop (𝓝 p)) : Tendsto (fun q => finiteWall c q (P q)) atTop (𝓝 (secularLimit c p)) := by
  let G := Gamma (1-I*p)
  have hpim : |p.im|<1/2 := p.abs_im_le_norm.trans_lt hp
  have hn : G≠0 := Gamma_ne_zero_of_re_pos (by simp [Complex.mul_re]; linarith [(abs_lt.mp hpim).1])
  have H := crestRatio_limit_of_moments hc hP hpim (crestValue_gamma hp hP) (crestMoment_gamma hp hP)
    (crestValue_gamma (by simpa using hp) hP.neg) (crestMoment_gamma (by simpa using hp) hP.neg)
  have hz : (2/c)^2/4=1/c^2 := by field_simp; ring
  have hlog (q:ℝ) : 2*q/(2/c) = c*q := by field_simp
  have R := reducedWall_limit (μ:=2/c) (by positivity) hP hpim (by simpa only [hlog] using H)
  simp only [hlog,hz] at R
  have h := (((crestValue_gamma hp hP).const_mul (-2)).mul (crestSlope_gamma hp hP)).mul R
  have hcoef : -2*G*(-G) = 2*G^2 := by ring
  change Tendsto _ _ (𝓝 ((-2*G*(-G))*_)) at h
  rw [hcoef] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(hP.norm.eventually (gt_mem_nhds hp)),
    (crestValue_gamma hp hP).eventually_ne hn, (crestSlope_gamma hp hP).eventually_ne (neg_ne_zero.mpr hn)] with q hq hpq ha hd
  exact (finiteWall_factor (c:=c) hq hpq.le ha hd).symm

/-- An outgoing Dirichlet zero with positive real momentum lies strictly
below the real axis. The current on a large finite interval has the outgoing
sign by its Jost normalization, independently of the sign of Im p. -/
theorem physical_pole_im_neg {g : ℝ} (hg : 0≤g) {p : ℂ} (hp : ‖p‖≤1/2) (hr : 0<p.re)
    (B : ℝ) (hw : rightJost g B p 0=0) : p.im<0 := by
  let f := rightJost g B p
  let v := rightJostSlope g B p
  have h1 := rightJost_normalized_atTop hg hp B
  have h2 := rightJostSlope_normalized_atTop hg hp B
  have hratio : Tendsto (fun x => v x/f x) atTop (𝓝 (I*p)) := by
    have hx := h2.div h1 (by norm_num : (1:ℂ)≠0)
    rw [div_one] at hx
    apply hx.congr
    exact fun x => div_div_div_cancel_right₀ (Complex.exp_ne_zero _) _ _
  have him : Tendsto (fun x => (v x/f x).im) atTop (𝓝 p.re) := by
    simpa [Function.comp_def] using (Complex.continuous_im.tendsto _).comp hratio
  obtain ⟨x,hx,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and (him.eventually (lt_mem_nhds hr))).exists
  have hf : f x ≠ 0 := by intro h; simp [h] at ht
  have hc : 0 < Twilight.spatialCurrent (f x) (v x) := by
    have eq : star (f x)*v x = (Complex.normSq (f x):ℂ)*(v x/f x) := by
      rw [Complex.star_def,Complex.normSq_eq_conj_mul_self]; field_simp
    unfold Twilight.spatialCurrent
    rw [eq,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_pos (Complex.normSq_pos.mpr hf) ht
  have flux := dirichlet_pole_flux hg hp B x hw
  have hn : 0 ≤ ∫ t in (0:ℝ)..x, Complex.normSq (rightJost g B p t) :=
    intervalIntegral.integral_nonneg hx.le (fun y _ => Complex.normSq_nonneg _)
  apply lt_of_not_ge
  intro h
  have hv : 0≤(p^2).im := by simpa [pow_two,Complex.mul_im] using
    (show 0≤p.re*p.im+p.im*p.re from add_nonneg (mul_nonneg hr.le h) (mul_nonneg h hr.le))
  have hle := mul_nonpos_of_nonpos_of_nonneg (show -2*(p^2).im ≤ 0 by linarith) hn
  change 0 < Twilight.spatialCurrent (rightJost g B p x) (rightJostSlope g B p x) at hc
  linarith

end ABCFormal.PoschlSeries
