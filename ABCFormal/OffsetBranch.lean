import Twilight.FixedModeRoots
import Twilight.GreenKernel
import Twilight.UniformThresholdAnalytic

/-! ## Outgoing well modes with a lower exterior potential

The well length is one. Its interior momentum is k, the exterior momentum is
sqrt(k²+s²), and the barrier momentum is sqrt(q²-k²). The two analytic
parameters are inverse height σ and the uncorrected penetration factor E.
-/
noncomputable section
open Filter Twilight
open scoped Topology
namespace ABCFormal.OffsetBranch

def exterior (s k : ℂ) : ℂ := (k^2+s^2)^(1/2:ℂ)

private def plusPart (v : BarrierParameters) : ℂ :=
  v.1.1*v.2*Complex.cos v.2 + scaledBarrierRoot v.1.1 v.2 * Complex.sin v.2
private def minusPart (v : BarrierParameters) : ℂ :=
  v.1.1*v.2*Complex.cos v.2 - scaledBarrierRoot v.1.1 v.2 * Complex.sin v.2
private def expCorr (ℓ : ℂ) (v : BarrierParameters) : ℂ :=
  Complex.exp (2*ℓ*v.1.1*v.2^2/(scaledBarrierRoot v.1.1 v.2+1))

private def correction (s ℓ : ℂ) (v : BarrierParameters) : ℂ :=
  Complex.I*(exterior s v.2-v.2) * (-plusPart v + v.1.2*minusPart v*expCorr ℓ v)

/-- Multiplication by the inverse height gives precisely the change of
outgoing momentum in both traveling exponentials. -/
def scaledOffset (s ℓ : ℂ) (v : BarrierParameters) : ℂ :=
  scaledMatching ℓ v + v.1.1 * correction s ℓ v

theorem scaledOffset_formula (s ℓ : ℂ) (v : BarrierParameters) :
    scaledOffset s ℓ v =
      (scaledBarrierRoot v.1.1 v.2-Complex.I*v.1.1*exterior s v.2)*plusPart v +
      v.1.2*(scaledBarrierRoot v.1.1 v.2+Complex.I*v.1.1*exterior s v.2)*
        minusPart v*expCorr ℓ v := by
  unfold scaledOffset scaledMatching correction plusPart minusPart expCorr
  ring

private def S : BarrierParameters →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)
private def E : BarrierParameters →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)
private def K : BarrierParameters →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ

private theorem correction_analytic {s ℓ a : ℂ} (hp : a^2+s^2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (correction s ℓ) (modeReference a) := by
  have hs : AnalyticAt ℂ (fun p : BarrierParameters => p.1.1) (modeReference a) := S.analyticAt _
  have he : AnalyticAt ℂ (fun p : BarrierParameters => p.1.2) (modeReference a) := E.analyticAt _
  have hk : AnalyticAt ℂ (fun p : BarrierParameters => p.2) (modeReference a) := K.analyticAt _
  have hr : AnalyticAt ℂ (fun p : BarrierParameters => scaledBarrierRoot p.1.1 p.2)
      (modeReference a) :=
    (analyticAt_const.sub ((hs.mul hk).pow 2)).cpow analyticAt_const
      (by simp [modeReference, Complex.slitPlane])
  have hp' : AnalyticAt ℂ (fun p : BarrierParameters => exterior s p.2) (modeReference a) :=
    ((hk.pow 2).add analyticAt_const).cpow analyticAt_const hp
  have hsin := (Complex.differentiable_sin.analyticAt _).comp hk
  have hcos := (Complex.differentiable_cos.analyticAt _).comp hk
  have h0 := (hs.mul hk).mul hcos
  have hcor : AnalyticAt ℂ (expCorr ℓ) (modeReference a) :=
    (Complex.differentiable_exp.analyticAt _).comp ((((analyticAt_const.mul hs).mul (hk.pow 2))).div
      (hr.add analyticAt_const) (by simp [modeReference]))
  exact (analyticAt_const.mul (hp'.sub hk)).mul
    (((h0.add (hr.mul hsin)).neg).add ((he.mul (h0.sub (hr.mul hsin))).mul hcor))

theorem offset_mode_analytic {s ℓ a : ℂ} (hp : a^2+s^2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (scaledOffset s ℓ) (modeReference a) :=
  (analyticAt_scaledMatching_mode ℓ a).add ((S.analyticAt _).mul (correction_analytic hp))

private theorem offset_augmented_deriv {s ℓ a : ℂ} (hp : a^2+s^2 ∈ Complex.slitPlane)
    (ha : Complex.sin a=0) (hc : Complex.cos a ≠ 0) :
    HasStrictFDerivAt (fun v : BarrierParameters => (v.1, scaledOffset s ℓ v))
      (modeAugmentedDerivative a hc : BarrierParameters →L[ℂ] BarrierParameters)
      (modeReference a) := by
  have hσ : HasStrictFDerivAt (fun v : BarrierParameters => v.1.1) S (modeReference a) :=
    hasStrictFDerivAt_fst.fst
  have hz : correction s ℓ (modeReference a) = 0 := by
    simp [correction, modeReference, plusPart, ha]
  have hcor := (hσ.mul (correction_analytic (ℓ:=ℓ) hp).hasStrictFDerivAt)
  have hzero : HasStrictFDerivAt (fun v : BarrierParameters => v.1.1 * correction s ℓ v) (0 : BarrierParameters →L[ℂ] ℂ)
      (modeReference a) := by
    apply hcor.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, smul_apply, hz, smul_eq_mul,
      show (modeReference a).1.1 = 0 from rfl, zero_mul, add_zero, zero_apply]
  have hsum := (hasStrictFDerivAt_scaledMatching_mode ℓ a ha).add hzero
  simpa only [add_zero, Pi.add_apply, scaledOffset] using! hasStrictFDerivAt_fst.prodMk hsum

/-- Unique analytic wavenumber branch near a simple sine mode. -/
theorem exists_offset_branch (s ℓ a : ℂ) (hp : a^2+s^2 ∈ Complex.slitPlane)
    (ha : Complex.sin a=0) (hc : Complex.cos a≠0) :
    ∃ g : ℂ × ℂ → ℂ, g 0=a ∧ AnalyticAt ℂ g 0 ∧
      (∀ᶠ v in 𝓝 (0 : ℂ × ℂ), scaledOffset s ℓ (v,g v)=0) ∧
      ∀ᶠ v in 𝓝 (modeReference a), scaledOffset s ℓ v=0 → v.2=g v.1 := by
  let F := fun v : BarrierParameters => (v.1,scaledOffset s ℓ v)
  let hf : HasStrictFDerivAt F (modeAugmentedDerivative a hc : BarrierParameters →L[ℂ] BarrierParameters) (modeReference a) := offset_augmented_deriv (ℓ:=ℓ) hp ha hc
  let gi := hf.localInverse F (modeAugmentedDerivative a hc) (modeReference a)
  let g : ℂ × ℂ → ℂ := fun v => (gi (v,0)).2
  have hbase : F (modeReference a)=0 := by simp [F, scaledOffset, modeReference, scaledMatching, ha]
  have hb : gi 0=modeReference a := by simpa only [gi,hbase] using hf.localInverse_apply_image
  have hg : g 0=a := congrArg Prod.snd hb
  have hagi : AnalyticAt ℂ gi 0 := by
    have haa : AnalyticAt ℂ F (modeReference a) :=
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ).analyticAt _ |>.prod (offset_mode_analytic hp)
    have h := (hf.toOpenPartialHomeomorph F).analyticAt_symm'
      hf.mem_toOpenPartialHomeomorph_source haa hf.hasFDerivAt.fderiv
    simpa only [gi,hf.localInverse_def,HasStrictFDerivAt.toOpenPartialHomeomorph_coe,hbase] using h
  have hins : ContinuousAt (fun v : ℂ × ℂ => (v,(0 : ℂ))) 0 := continuousAt_id.prodMk continuousAt_const
  have hgr : AnalyticAt ℂ g 0 :=
    (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ).analyticAt _ |>.comp
      (hagi.comp (f:=fun v : ℂ × ℂ => (v,(0 : ℂ))) (analyticAt_id.prod analyticAt_const))
  refine ⟨g,hg,hgr,?_,?_⟩
  · have hi : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ), F (gi (v,0))=(v,0) := by
      have hh := hf.eventually_right_inverse
      change ∀ᶠ y in 𝓝 (F (modeReference a)), F (gi y)=y at hh
      rw [hbase] at hh
      exact hins.tendsto.eventually hh
    filter_upwards [hi] with v hv
    have hfirst : (gi (v,0)).1=v := congrArg Prod.fst hv
    have hsecond : scaledOffset s ℓ (gi (v,0))=0 := congrArg Prod.snd hv
    change scaledOffset s ℓ (v,(gi (v,0)).2)=0
    rwa [show (v,(gi (v,0)).2)=gi (v,0) from Prod.ext hfirst.symm rfl]
  · filter_upwards [hf.eventually_left_inverse] with v hv hzero
    change gi (F v)=v at hv
    have he : F v=(v.1,0) := Prod.ext rfl hzero
    rw [he] at hv
    exact (congrArg Prod.snd hv).symm

theorem denominator_factor (k p K L : ℂ) (hk : k ≠ 0) (hK : K ≠ 0) :
    originValue k (interfaceValue p K L) (interfaceSlope p K L) =
      (1/2:ℂ)*(1-Complex.I*p/K)*(Complex.cos k+K/k*Complex.sin k)*Complex.exp (K*L) +
      (1/2:ℂ)*(1+Complex.I*p/K)*(Complex.cos k-K/k*Complex.sin k)*Complex.exp (-(K*L)) := by
  unfold originValue interfaceValue interfaceSlope
  simp only [sinhOverK, ite_eq_right hK, sineQuotient,ite_eq_right hk,Complex.cosh,Complex.sinh]
  generalize Complex.cos k = c
  generalize Complex.sin k = u
  generalize Complex.exp (K*L) = e
  generalize Complex.exp (-(K*L)) = f
  simp only [div_eq_mul_inv]
  have hv : K*K⁻¹=1 := mul_inv_cancel₀ hK
  linear_combination (k⁻¹*u*(K*(e-f)+Complex.I*p*(e+f))/2)*hv

/-- Exact recombination into the outgoing solution at the origin. -/
theorem offset_physical {σ k : ℂ} (s ℓ : ℂ) (hσ : σ ≠ 0) (hk : k ≠ 0)
    (hr : scaledBarrierRoot σ k ≠ 0) (hr1 : scaledBarrierRoot σ k+1 ≠ 0) :
    scaledOffset s ℓ ((σ,Complex.exp (-2*ℓ/σ)), k) =
      2*σ*scaledBarrierRoot σ k*k*Complex.exp (-(scaledBarrierRoot σ k/σ*ℓ)) *
      originValue k (interfaceValue (exterior s k) (scaledBarrierRoot σ k/σ) ℓ)
                    (interfaceSlope (exterior s k) (scaledBarrierRoot σ k/σ) ℓ) := by
  let r := scaledBarrierRoot σ k
  let p := exterior s k
  have hr' : r ≠ 0 := hr
  have hk' : r/σ ≠ 0 := div_ne_zero hr' hσ
  have hexp : Complex.exp (-2*ℓ/σ)*Complex.exp (2*ℓ*σ*k^2/(r+1)) =
      Complex.exp (-(r/σ*ℓ))*Complex.exp (-(r/σ*ℓ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hc : σ*k^2/(r+1) = (1-r)/σ := by
      apply (div_eq_div_iff hr1 hσ).2
      linear_combination (scaledBarrierRoot_sq σ k)
    rw [show 2*ℓ*σ*k^2/(r+1) = 2*ℓ*(σ*k^2/(r+1)) by ring, hc]
    ring
  have hec : Complex.exp (-(r/σ*ℓ)) * Complex.exp (r/σ*ℓ) = 1 := by
    rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  rw [scaledOffset_formula]
  change (r-Complex.I*σ*p)*(σ*k*Complex.cos k+r*Complex.sin k)+
      Complex.exp (-2*ℓ/σ)*(r+Complex.I*σ*p)*(σ*k*Complex.cos k-r*Complex.sin k)*
      Complex.exp (2*ℓ*σ*k^2/(r+1)) = _
  rw [show Complex.exp (-2*ℓ/σ)*(r+Complex.I*σ*p)*(σ*k*Complex.cos k-r*Complex.sin k)*
       Complex.exp (2*ℓ*σ*k^2/(r+1)) =
       (r+Complex.I*σ*p)*(σ*k*Complex.cos k-r*Complex.sin k)*
       (Complex.exp (-2*ℓ/σ)*Complex.exp (2*ℓ*σ*k^2/(r+1))) by ring,hexp]
  change _ = 2*σ*r*k*Complex.exp (-(r/σ*ℓ))*
    (originValue k (interfaceValue p (r/σ) ℓ) (interfaceSlope p (r/σ) ℓ))
  rw [denominator_factor k p (r/σ) ℓ hk hk']
  have halg (a b ep em : ℂ) :
      2 * σ * r * k * em *
        (1 / 2 * (1 - Complex.I * p / (r / σ)) * (a + r / σ / k * b) * ep +
          1 / 2 * (1 + Complex.I * p / (r / σ)) * (a - r / σ / k * b) * em) =
      (r - Complex.I * σ * p) * (σ * k * a + r * b) * (em * ep) +
        (r + Complex.I * σ * p) * (σ * k * a - r * b) * (em * em) := by
    field_simp
  rw [halg, hec]
  ring

/-- On the positive real axis the exterior branch selects the outgoing sign. -/
theorem exterior_real (s x : ℝ) :
    exterior (s:ℂ) (x:ℂ) = (Real.sqrt (x^2+s^2):ℂ) := by
  have hx : 0 ≤ x^2+s^2 := by positivity
  rw [exterior,Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  push_cast
  rfl

theorem exterior_sq (s k : ℂ) : exterior s k ^ 2=k^2+s^2 := by
  simpa only [exterior,one_div,Nat.cast_ofNat] using
    Complex.cpow_nat_inv_pow (k^2+s^2) (by norm_num : (2:ℕ)≠0)

private theorem interior_pos_mem (s : ℝ) :
    (Real.pi:ℂ)^2+(s:ℂ)^2 ∈ Complex.slitPlane := by
  left
  have h : 0 < Real.pi^2+s^2 := by positivity
  change 0 < ((Real.pi:ℂ)^2+(s:ℂ)^2).re
  norm_cast

theorem physical_height_tendsto (s : ℝ) :
    Tendsto (fun b : ℝ => Real.sqrt (b^2-s^2)) atTop atTop := by
  have hsq : Tendsto (fun b : ℝ => b^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hsub : Tendsto (fun b : ℝ => b^2-s^2) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(s^2)) hsq
  simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hsub

theorem exists_physical_offset_ground (s L : ℝ) (hL : 0<L) :
    ∃ k p : ℝ → ℂ, Tendsto k atTop (𝓝 (Real.pi:ℂ)) ∧
      Tendsto p atTop (𝓝 (Real.sqrt (Real.pi^2+s^2):ℂ)) ∧
      (∀ b, p b^2=k b^2+(s:ℂ)^2) ∧ (∀ b, p b=exterior s (k b)) ∧
      (∀ᶠ b : ℝ in atTop, scaledOffset s L ((1/(Real.sqrt (b^2-s^2):ℂ),
        Complex.exp (-2*(L:ℂ)*(Real.sqrt (b^2-s^2):ℂ))), k b)=0) ∧
      ∀ᶠ b : ℝ in atTop, originValue (k b)
        (interfaceValue (p b) (rightBarrierRoot b (p b)) L)
        (interfaceSlope (p b) (rightBarrierRoot b (p b)) L) = 0 := by
  let a : ℂ := Real.pi
  have hsin : Complex.sin a=0 := Complex.sin_pi
  have hcos : Complex.cos a≠0 := by simp [a]
  obtain ⟨g,hg,hga,hgz,-⟩ := exists_offset_branch s L a (interior_pos_mem s) hsin hcos
  let q := fun b : ℝ => Real.sqrt (b^2-s^2)
  let v := fun b : ℝ => (1/(q b:ℂ),Complex.exp (-2*(L:ℂ)*q b))
  have hq : Tendsto q atTop atTop := physical_height_tendsto s
  have hv : Tendsto v atTop (𝓝 0) := (physical_parameters_tendsto hL).comp hq
  let k := fun b : ℝ => g (v b)
  let p := fun b : ℝ => exterior s (k b)
  have hk : Tendsto k atTop (𝓝 a) := by
    simpa only [k,hg,Function.comp_def] using hga.continuousAt.tendsto.comp hv
  have han : AnalyticAt ℂ (exterior s) a :=
    ((analyticAt_id.pow 2).add analyticAt_const).cpow analyticAt_const (interior_pos_mem s)
  have hp : Tendsto p atTop (𝓝 (Real.sqrt (Real.pi^2+s^2):ℂ)) := by
    simpa only [p,a,exterior_real,Function.comp_def] using han.continuousAt.tendsto.comp hk
  refine ⟨k,p,hk,hp,fun b => exterior_sq s (k b),fun _ => rfl,hv.eventually hgz,?_⟩
  have hsk : Tendsto (fun b => ((v b).1,k b)) atTop (𝓝 (0,a)) :=
    ((continuous_fst.tendsto 0).comp hv).prodMk_nhds hk
  have ha0 : a ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hroots : ContinuousAt (fun v : ℂ × ℂ => scaledBarrierRoot v.1 v.2) (0,a) := by
    exact ((continuousAt_const.sub ((continuousAt_fst.mul continuousAt_snd).pow 2)).cpow
      continuousAt_const (by simp [Complex.slitPlane]))
  have hrt : Tendsto (fun b => scaledBarrierRoot (v b).1 (k b)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using hroots.tendsto.comp hsk
  have hgood₁ := hrt.eventually_ne (by norm_num : (1:ℂ)≠0)
  have hgood₂ := (hrt.add_const 1).eventually_ne (by norm_num : (1:ℂ)+1≠0)
  filter_upwards [hgood₁,hgood₂,hk.eventually_ne ha0,hq.eventually (eventually_gt_atTop (0:ℝ)),
    hv.eventually hgz,eventually_gt_atTop (|s|+1)] with b hr hr1 hkn hqb hzero hbig
  have hqc : (q b:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hqb.ne'
  have hσ : (v b).1 ≠ 0 := one_div_ne_zero hqc
  have he : -2*(L:ℂ)/(v b).1 = -2*(L:ℂ)*q b := by dsimp [v]; field_simp
  have hid := offset_physical s (L:ℂ) hσ hkn hr hr1
  rw [he] at hid
  change scaledOffset s (L:ℂ) ((1/(q b:ℂ),Complex.exp (-2*(L:ℂ)*q b)),k b)=0 at hzero
  rw [hzero] at hid
  have hz := (mul_eq_zero.mp hid.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ) hr) hkn)
      (Complex.exp_ne_zero _))
  have hnn : 0 ≤ b^2-s^2 := by
    have hx : |s|≤b := by linarith
    nlinarith [pow_le_pow_left₀ (abs_nonneg s) hx 2,sq_abs s]
  have hsqr : (q b:ℂ)^2=(b:ℂ)^2-(s:ℂ)^2 := by exact_mod_cast Real.sq_sqrt hnn
  have hsquare : (scaledBarrierRoot (v b).1 (k b)/(v b).1)^2 =
      (rightBarrierRoot b (p b))^2 := by
    rw [div_pow,scaledBarrierRoot_sq,rightBarrierRoot_sq,show p b^2 = _ from exterior_sq s (k b)]
    dsimp [v]
    field_simp [hqc]
    linear_combination hsqr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with h|h
  · simpa only [h] using hz
  · simpa only [h,interfaceValue,interfaceSlope,neg_mul,Complex.cosh_neg,sinhOverK_neg,neg_sq] using hz

end ABCFormal.OffsetBranch
