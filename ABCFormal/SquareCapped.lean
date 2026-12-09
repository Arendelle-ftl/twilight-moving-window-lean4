import ABCFormal.SquareCut
import Twilight.WidthCoefficient
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Exact full-space overlap for the crest-capped rectangular ground state.
The input extends exponentially beyond the end of the finite barrier. -/
noncomputable section
namespace ABCFormal.Square
open Filter MeasureTheory Set Real Twilight
open scoped Topology

def capTransfer (s b y : ℝ) : ℝ :=
  h s 1 * Real.cosh (b*y) + Real.cosh s * (Real.sinh (b*y)/b)

def capFullOverlap (s b L k K : ℝ) : ℝ :=
  (∫ x : ℝ in (0)..1, h s x * Real.sin (k*x)) +
  (∫ y : ℝ in (0)..L, capTransfer s b y * (Real.sin k*Real.exp (-(K*y)))) +
  (∫ y : ℝ in Ioi 0, (capTransfer s b L+slope s b L*y) *
    (Real.sin k * Real.exp (-(K*L)) * Real.exp (-(K*y))))

private theorem cap_well_deriv (s x : ℝ) : HasDerivAt (h s) (Real.cosh (s*x)) x := by
  change HasDerivAt (fun y => h s y) _ x
  by_cases hs : s=0
  · subst s; simpa [h, id_def] using! hasDerivAt_id x
  · simp only [h,ite_eq_right hs]
    apply (((Real.hasDerivAt_sinh _).comp x ((hasDerivAt_id x).const_mul s)).div_const s).congr_deriv
    dsimp; field_simp

private theorem cap_well_second (s x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cosh (s*t)) (s^2 * h s x) x := by
  apply ((Real.hasDerivAt_cosh _).comp x ((hasDerivAt_id x).const_mul s)).congr_deriv
  dsimp
  by_cases hs : s=0
  · simp [hs]
  · simp only [h,ite_eq_right hs]; field_simp

private theorem cap_transfer_deriv (s b y : ℝ) (hb : b≠0) :
    HasDerivAt (capTransfer s b) (slope s b y) y := by
  apply ((((Real.hasDerivAt_cosh _).comp y ((hasDerivAt_id y).const_mul b)).const_mul (h s 1)).add
    ((((Real.hasDerivAt_sinh _).comp y ((hasDerivAt_id y).const_mul b)).div_const b).const_mul (Real.cosh s))).congr_deriv
  dsimp [slope]; field_simp

private theorem cap_transfer_second (s b y : ℝ) (hb : b≠0) :
    HasDerivAt (slope s b) (b^2*capTransfer s b y) y := by
  apply ((((hasDerivAt_const y b).mul ((Real.hasDerivAt_sinh _).comp y ((hasDerivAt_id y).const_mul b))).mul_const (h s 1)).add
    (((Real.hasDerivAt_cosh _).comp y ((hasDerivAt_id y).const_mul b)).mul_const (Real.cosh s))).congr_deriv
  dsimp [capTransfer]; field_simp; ring

private theorem cap_segment_overlap {f df p dp : ℝ→ℝ} {V E : ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hf' : ∀ x, HasDerivAt df (V*f x) x)
    (hp : ∀ x, HasDerivAt p (dp x) x) (hp' : ∀ x, HasDerivAt dp ((V-E)*p x) x)
    (L : ℝ) : E*(∫ x : ℝ in (0)..L, f x*p x) =
    (df L*p L-f L*dp L)-(df 0*p 0-f 0*dp 0) := by
  have D (x : ℝ) : HasDerivAt (fun y => df y*p y-f y*dp y) (E*(f x*p x)) x := by
    apply (((hf' x).mul (hp x)).sub ((hf x).mul (hp' x))).congr_deriv
    ring
  have Hc : Continuous (fun x => E*(f x*p x)) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).mul
      (continuous_iff_continuousAt.mpr (fun x => (hp x).continuousAt)))
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => D x) (Hc.intervalIntegrable ..)

theorem affine_exp_overlap (U V A : ℝ) {K : ℝ} (hK : 0<K) :
    (∫ y : ℝ in Ioi 0, (U+V*y)*(A*Real.exp (-(K*y)))) = A*(U/K+V/K^2) := by
  have h0 : IntegrableOn (fun y : ℝ => Real.exp (-(K*y))) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hK) 0
  have h1 : IntegrableOn (fun y : ℝ => y*Real.exp (-(K*y))) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1)
      (by norm_num) zero_lt_one hK
  have i0 : (∫ y : ℝ in Ioi 0, Real.exp (-(K*y))) = 1/K := by
    simpa [neg_mul] using integral_exp_mul_Ioi (neg_lt_zero.mpr hK) 0
  have i1 : (∫ y : ℝ in Ioi 0, y*Real.exp (-(K*y))) = 1/K^2 := by
    have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) hK
    have hG : Real.Gamma 2=1 := by simp
    norm_num [hG] at hh
    simpa [div_pow] using hh
  simp_rw [show ∀ y : ℝ, (U+V*y)*(A*Real.exp (-(K*y)))=
    (A*U)*Real.exp (-(K*y))+(A*V)*(y*Real.exp (-(K*y))) by intro y; ring]
  rw [integral_add (h0.const_mul _) (h1.const_mul _),integral_const_mul,integral_const_mul,i0,i1]
  ring

/-- Lagrange's identity on the well, the barrier and the affine zero-energy
exterior. Both terms from the semi-infinite exterior are retained. -/
theorem capFullOverlap_eq {s b L k K : ℝ} (hb : 0<b) (hK : 0<K) (hE : 0<k^2+s^2)
    (hdisp : b^2-K^2=k^2+s^2) (hmatch : k*Real.cos k = -K*Real.sin k) :
    capFullOverlap s b L k K =
      b^2 * (Real.sin k*Real.exp (-(K*L))) / (k^2+s^2) *
        (capTransfer s b L/K+slope s b L/K^2) := by
  let E := k^2+s^2
  have hp (x : ℝ) : HasDerivAt (fun y => Real.sin (k*y)) (k*Real.cos (k*x)) x := by
    apply ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul k)).congr_deriv
    simp; ring
  have hp' (x : ℝ) : HasDerivAt (fun y => k*Real.cos (k*y)) ((s^2-E)*Real.sin (k*x)) x := by
    apply (((Real.hasDerivAt_cos _).comp x ((hasDerivAt_id x).const_mul k)).const_mul k).congr_deriv
    dsimp [E]; ring
  let g := fun y : ℝ => Real.sin k*Real.exp (-(K*y))
  have hg (y : ℝ) : HasDerivAt g (-K*g y) y := by
    apply ((((hasDerivAt_id y).const_mul K).neg.exp).const_mul (Real.sin k)).congr_deriv
    dsimp [g]; ring
  have hg' (y : ℝ) : HasDerivAt (fun z => -K*g z) ((b^2-E)*g y) y := by
    apply ((hg y).const_mul (-K)).congr_deriv
    change -K*(-K*g y) = (b^2-(k^2+s^2))*g y
    linear_combination -(g y)*hdisp
  have h1 := cap_segment_overlap (cap_well_deriv s) (cap_well_second s) hp hp' 1
  have h2 := cap_segment_overlap (cap_transfer_deriv s b · hb.ne') (cap_transfer_second s b · hb.ne') hg hg' L
  simp only [mul_zero,Real.sin_zero,Real.cos_zero,mul_one] at h1
  have h0 : h s 0=0 := by simp [h]
  rw [h0,hmatch] at h1
  have hu : capTransfer s b 0=h s 1 := by simp [capTransfer]
  have hv : slope s b 0=Real.cosh s := by simp [slope]
  have hg0 : g 0=Real.sin k := by simp [g]
  rw [hu,hv,hg0] at h2
  unfold capFullOverlap
  rw [affine_exp_overlap _ _ _ hK]
  change _+ (∫ y : ℝ in (0)..L, capTransfer s b y * g y)+ _ = _
  have h23 : E*((∫ x in (0:ℝ)..1, h s x*Real.sin (k*x))+
    (∫ y in (0:ℝ)..L, capTransfer s b y*g y)) =
    slope s b L*g L+K*g L*capTransfer s b L := by linear_combination h1+h2
  have H1 : (∫ x in (0:ℝ)..1, h s x*Real.sin (k*x))+
      (∫ y in (0:ℝ)..L, capTransfer s b y*g y) =
      (slope s b L*g L+K*g L*capTransfer s b L)/E := by field_simp [show E≠0 from hE.ne']; linarith only [h23]
  rw [H1]
  dsimp [g,E]
  rw [show b^2=K^2+(k^2+s^2) by linarith only [hdisp]]
  field_simp [hK.ne',hE.ne']
  ring

private theorem high_capTransfer {L : ℝ} (s : ℝ) (hL : 0<L) :
    Tendsto (fun b : ℝ => 2*capTransfer s b L / Real.exp (b*L)) atTop (𝓝 (h s 1)) := by
  have hi : Tendsto (fun b : ℝ => Real.cosh s / b) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2) (Tendsto.atTop_mul_const hL tendsto_id))
  have hc : Tendsto (fun _ : ℝ => h s 1) atTop (𝓝 (h s 1)) := tendsto_const_nhds
  have H := (hc.add hi).add ((hc.sub hi).mul he)
  simp only [add_zero,sub_zero,mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  dsimp
  rw [capTransfer,Real.cosh_eq (b*L),Real.sinh_eq (b*L),Real.exp_neg,Real.exp_neg,
    show Real.exp (2*(b*L)) = Real.exp (b*L)^2 from Real.exp_nat_mul _ 2]
  field_simp [hb.ne',(Real.exp_pos _).ne']
  ring

/-- The reference momentum is constructed from the lowest capped eigenvalue
condition. Its well coefficient is one, so the limiting boxed state is sin(πx). -/
theorem cap_ground_full_limit (s : ℝ) {L : ℝ} (hL : 0<L) :
    Tendsto (fun q : ℝ =>
      capFullOverlap s (Real.sqrt (q^2+s^2)) L (asymptoticReferenceRoot q)
        (barrierMomentum q (asymptoticReferenceRoot q)))
      atTop (𝓝 (Real.pi*h s 1/(Real.pi^2+s^2))) := by
  let k := asymptoticReferenceRoot
  let b := fun q : ℝ => Real.sqrt (q^2+s^2)
  let K := fun q : ℝ => barrierMomentum q (k q)
  let E := fun q : ℝ => (k q)^2+s^2
  have hk : Tendsto k atTop (𝓝 Real.pi) := tendsto_asymptoticReferenceRoot
  have hKr : Tendsto (fun q : ℝ => K q/q) atTop (𝓝 1) := tendsto_barrierMomentum_reference_ratio
  have hbr : Tendsto (fun q : ℝ => b q/q) atTop (𝓝 1) :=
    high_momentum_ratio (fun _ => s^2) (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
  have hb : Tendsto b atTop atTop := by
    apply ((Tendsto.pos_mul_atTop (by norm_num : (0:ℝ)<1) hbr tendsto_id)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    exact div_mul_cancel₀ _ hq.ne'
  have hK : Tendsto K atTop atTop := by
    apply ((Tendsto.pos_mul_atTop (by norm_num : (0:ℝ)<1) hKr tendsto_id)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    exact div_mul_cancel₀ _ hq.ne'
  have hE : Tendsto E atTop (𝓝 (Real.pi^2+s^2)) := (hk.pow 2).add_const (s^2)
  have hd : ∀ᶠ q : ℝ in atTop, (b q)^2-(K q)^2=E q ∧
      k q*Real.cos (k q) = -K q*Real.sin (k q) ∧ Real.sin (k q)=k q/q := by
    filter_upwards [eventually_gt_atTop Real.pi] with q hq
    have hq0 := Real.pi_pos.trans hq
    obtain ⟨hi,hr⟩ := asymptoticReferenceRoot_spec hq0
    have hlo := hi.2.trans hq
    have hks : (K q)^2=q^2-(k q)^2 := barrierMomentum_sq (sq_le_sq₀ hi.1.le hq0.le |>.2 hlo.le)
    have he := referenceRoot_matching hq0 hi.1 hlo.le hr
    have hbs : (b q)^2=q^2+s^2 := Real.sq_sqrt (by positivity)
    refine ⟨by dsimp [E]; rw [hks,hbs]; ring,?_,(referenceRoot_trig hq0 hi.1 hlo.le hr).1⟩
    change k q * Real.cos (k q) = -barrierMomentum q (k q)*Real.sin (k q)
    change Real.cos (k q)+barrierMomentum q (k q)/k q*Real.sin (k q)=0 at he
    have hkn : k q≠0 := hi.1.ne'
    field_simp [hkn] at he
    linarith only [he]
  have hBK : Tendsto (fun q : ℝ => b q/K q) atTop (𝓝 1) := by
    have h := hbr.div hKr one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),hK.eventually_gt_atTop 0] with q hq hKq
    dsimp; field_simp [hq.ne',hKq.ne']
  have hgap : Tendsto (fun q : ℝ => b q-K q) atTop (𝓝 0) := by
    apply (hE.div_atTop (hb.atTop_add_atTop hK)).congr'
    filter_upwards [hd,hb.eventually_gt_atTop 0,hK.eventually_gt_atTop 0] with q hq hbp hkp
    apply (div_eq_iff (add_pos hbp hkp).ne').mpr
    linarith only [hq.1]
  have hg : Tendsto (fun q : ℝ => Real.exp ((b q-K q)*L)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp (hgap.mul_const L))
  have he₀ : 0<Real.pi^2+s^2 := by positivity
  have ha := ((hk.mul hbr).mul hg).div hE he₀.ne'
  have hU := (high_capTransfer s hL).comp hb
  have hV := (high_slope_limit s hL).comp hb
  have H := (ha.mul (((hBK.mul hU).add ((hBK.pow 2).mul hV)).div_const 2))
  have hconst : (Real.pi*1*1/(Real.pi^2+s^2))*
      ((1*h s 1 + (1:ℝ)^2*h s 1)/2)=Real.pi*h s 1/(Real.pi^2+s^2) := by ring
  rw [hconst] at H
  apply H.congr'
  filter_upwards [hd,hb.eventually_gt_atTop 0, hK.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℝ), hE.eventually (Ioi_mem_nhds he₀)] with q ht hbp hkp hq0 hEp
  dsimp only [Function.comp_apply]
  rw [capFullOverlap_eq hbp hkp hEp ht.1 ht.2.1,ht.2.2]
  change k q*(b q/q)*Real.exp ((b q-K q)*L)/E q *
      ((b q/K q*(2*capTransfer s (b q) L/Real.exp (b q*L))+
        (b q/K q)^2*(2*slope s (b q) L/(b q*Real.exp (b q*L))))/2) =
    (b q)^2*(k q/q*Real.exp (-(K q*L)))/E q*(capTransfer s (b q) L/K q + slope s (b q) L/(K q)^2)
  rw [sub_mul,sub_eq_add_neg,Real.exp_add]
  field_simp [hbp.ne',hkp.ne',hq0.ne',(Real.exp_pos _).ne',show E q≠0 from ne_of_gt hEp]

end ABCFormal.Square
