import ABCFormal.OffsetBranch
import Twilight.SineHilbert
import Twilight.ResonanceAsymptotics

/-! Outgoing Green residue in the well, for an exterior shifted by a fixed
amount. At the first pole the signed energy residue tends to the normalized
Dirichlet ground-state projection. The variable k is the well momentum. -/
noncomputable section
open Filter Twilight ABCFormal.OffsetBranch
open scoped Topology
namespace ABCFormal.OffsetResidue

def zeta (L : ℂ) (v : BarrierParameters) : ℂ :=
  v.1.2 * Complex.exp (2*L*v.1.1*v.2^2/(scaledBarrierRoot v.1.1 v.2+1))

def waveA (s L : ℂ) (v : BarrierParameters) : ℂ :=
  let r := scaledBarrierRoot v.1.1 v.2
  let ip := Complex.I*v.1.1*exterior s v.2
  v.1.1*v.2*((r-ip)+(r+ip)*zeta L v)

def waveB (s L : ℂ) (v : BarrierParameters) : ℂ :=
  let r := scaledBarrierRoot v.1.1 v.2
  let ip := Complex.I*v.1.1*exterior s v.2
  r*((r-ip)-(r+ip)*zeta L v)

/-- Coefficient of sin(ky) in the normalized outgoing solution after
propagation back from y=1 to the origin. -/
def waveSin (s L : ℂ) (v : BarrierParameters) : ℂ :=
  waveA s L v * Complex.sin v.2 - waveB s L v * Complex.cos v.2

theorem waveCos_eq (s L : ℂ) (v : BarrierParameters) :
    waveA s L v * Complex.cos v.2 + waveB s L v * Complex.sin v.2 =
      scaledOffset s L v := by
  let r := scaledBarrierRoot v.1.1 v.2
  let ip := Complex.I*v.1.1*exterior s v.2
  let p := v.1.1*v.2*Complex.cos v.2
  let b := r*Complex.sin v.2
  let e := Complex.exp (2*L*v.1.1*v.2^2/(r+1))
  rw [scaledOffset_formula]
  change _ = (r-ip)*(p+b)+v.1.2*(r+ip)*(p-b)*e
  dsimp [r,ip,p,b,e]
  dsimp [waveA, waveB, zeta]
  ring

def outWave (s L : ℂ) (v : BarrierParameters) (y : ℂ) : ℂ :=
  waveA s L v * Complex.cos (v.2*(1-y)) + waveB s L v * Complex.sin (v.2*(1-y))

theorem outWave_origin_basis (s L : ℂ) (v : BarrierParameters) (y : ℂ) :
    outWave s L v y = scaledOffset s L v * Complex.cos (v.2*y) +
      waveSin s L v * Complex.sin (v.2*y) := by
  rw [← waveCos_eq]
  simp only [outWave, waveSin, mul_sub, mul_one, Complex.cos_sub, Complex.sin_sub]
  ring

theorem waveAB_continuous {s L a : ℂ} (hp : a^2+s^2 ∈ Complex.slitPlane) :
    ContinuousAt (waveA s L) (modeReference a) ∧ ContinuousAt (waveB s L) (modeReference a) := by
  have hs : ContinuousAt (fun v : BarrierParameters => v.1.1) (modeReference a) := by fun_prop
  have he : ContinuousAt (fun v : BarrierParameters => v.1.2) (modeReference a) := by fun_prop
  have hk : ContinuousAt (fun v : BarrierParameters => v.2) (modeReference a) := by fun_prop
  have hr : ContinuousAt (fun v : BarrierParameters => scaledBarrierRoot v.1.1 v.2) (modeReference a) :=
    ((continuousAt_const.sub ((hs.mul hk).pow 2)).cpow continuousAt_const
      (by simp [modeReference, Complex.slitPlane]))
  have hpp : ContinuousAt (fun v : BarrierParameters => exterior s v.2) (modeReference a) :=
    ((hk.pow 2).add continuousAt_const).cpow continuousAt_const hp
  have hz : ContinuousAt (zeta L) (modeReference a) :=
    he.mul (((((continuousAt_const.mul hs).mul (hk.pow 2))).div
      (hr.add continuousAt_const) (by simp [modeReference])).cexp)
  have hip : ContinuousAt (fun v : BarrierParameters => Complex.I*v.1.1*exterior s v.2) (modeReference a) := (continuousAt_const.mul hs).mul hpp
  exact ⟨(hs.mul hk).mul ((hr.sub hip).add ((hr.add hip).mul hz)),
    hr.mul ((hr.sub hip).sub ((hr.add hip).mul hz))⟩

theorem waveAB_analytic {s L a : ℂ} (hp : a^2+s^2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (waveA s L) (modeReference a) ∧ AnalyticAt ℂ (waveB s L) (modeReference a) := by
  let project := ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ
  have hs : AnalyticAt ℂ (fun v : BarrierParameters => v.1.1) (modeReference a) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp project).analyticAt _
  have he : AnalyticAt ℂ (fun v : BarrierParameters => v.1.2) (modeReference a) :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp project).analyticAt _
  have hk : AnalyticAt ℂ (fun v : BarrierParameters => v.2) (modeReference a) :=
    (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ).analyticAt _
  have hr : AnalyticAt ℂ (fun v : BarrierParameters => scaledBarrierRoot v.1.1 v.2) (modeReference a) :=
    (analyticAt_const.sub ((hs.mul hk).pow 2)).cpow analyticAt_const
      (by simp [modeReference, Complex.slitPlane])
  have hpp : AnalyticAt ℂ (fun v : BarrierParameters => exterior s v.2) (modeReference a) :=
    ((hk.pow 2).add analyticAt_const).cpow analyticAt_const hp
  have hz : AnalyticAt ℂ (zeta L) (modeReference a) :=
    he.mul ((Complex.differentiable_exp.analyticAt _).comp
      ((((analyticAt_const.mul hs).mul (hk.pow 2))).div (hr.add analyticAt_const) (by simp [modeReference])))
  have hip : AnalyticAt ℂ (fun v : BarrierParameters => Complex.I*v.1.1*exterior s v.2) (modeReference a) :=
    (analyticAt_const.mul hs).mul hpp
  exact ⟨(hs.mul hk).mul ((hr.sub hip).add ((hr.add hip).mul hz)),
    hr.mul ((hr.sub hip).sub ((hr.add hip).mul hz))⟩

theorem waveSin_continuous {s L a : ℂ} (hp : a^2+s^2 ∈ Complex.slitPlane) :
    ContinuousAt (waveSin s L) (modeReference a) := by
  obtain ⟨hA,hB⟩ := waveAB_continuous (L:=L) hp
  exact (hA.mul (Complex.continuous_sin.comp continuous_snd).continuousAt).sub (hB.mul (Complex.continuous_cos.comp continuous_snd).continuousAt)

@[simp] theorem waveSin_base (s L a : ℂ) : waveSin s L (modeReference a) = -Complex.cos a := by
  simp [waveSin, waveA, waveB, zeta, modeReference]

def derivativeK (s L : ℂ) (v : BarrierParameters) : ℂ :=
  fderiv ℂ (scaledOffset s L) v ((0,0),1)

theorem derivativeK_deriv {s L : ℂ} {v : BarrierParameters}
    (ha : AnalyticAt ℂ (scaledOffset s L) v) :
    HasDerivAt (fun k : ℂ => scaledOffset s L (v.1,k)) (derivativeK s L v) v.2 := by
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt v.2
    ((hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id v.2))

theorem derivativeK_continuous {s L a : ℂ} (hp : a^2+s^2 ∈ Complex.slitPlane) :
    ContinuousAt (derivativeK s L) (modeReference a) :=
  ((offset_mode_analytic (ℓ:=L) hp).fderiv.differentiableAt.clm_apply
    (differentiableAt_const ((0,0),(1:ℂ)))).continuousAt

theorem derivativeK_base {s L a : ℂ} (hp : a^2+s^2 ∈ Complex.slitPlane) :
    derivativeK s L (modeReference a) = Complex.cos a := by
  have h := derivativeK_deriv (offset_mode_analytic (ℓ:=L) hp)
  have he : (fun k : ℂ => scaledOffset s L ((modeReference a).1,k)) = Complex.sin := by
    funext k
    simp [modeReference, scaledOffset, scaledMatching]
  rw [he] at h
  exact h.unique (Complex.hasDerivAt_sin a)

def signedResidue (s L : ℂ) (v : BarrierParameters) : ℂ :=
  -2 * waveSin s L v / derivativeK s L v

theorem signedResidue_limit {s L a : ℂ} (hp : a^2+s^2 ∈ Complex.slitPlane)
    (hc : Complex.cos a ≠ 0) : Tendsto (signedResidue s L) (𝓝 (modeReference a)) (𝓝 2) := by
  have h : ContinuousAt (signedResidue s L) (modeReference a) :=
    (continuousAt_const.mul (waveSin_continuous hp)).div (derivativeK_continuous hp)
      (by rwa [derivativeK_base hp])
  have hbase : signedResidue s L (modeReference a) = 2 := by
    rw [signedResidue, waveSin_base, derivativeK_base hp]
    field_simp [hc]
  simpa only [hbase] using h.tendsto

/-- Unnormalized preparation sin(πx) on the unit well. -/
def firstOverlap (k : ℂ) : ℂ :=
  ∫ x : ℝ in (0)..1, Complex.sin (k*x)*sineModeFunction 0 x

theorem firstOverlap_continuous : Continuous firstOverlap := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold sineModeFunction
  fun_prop

theorem firstOverlap_at_pi : firstOverlap (Real.pi : ℂ) = 1/2 := by
  simpa [firstOverlap,sineModeFunction,modeFrequency] using integral_sineMode_mul 0 0

/-- Coefficient of the pole in the scalar survival amplitude for the normalized
initial state √2 sin(πx). The analytic residue uses a bilinear square. -/
def groundPole (s L : ℂ) (v : BarrierParameters) : ℂ :=
  2 * signedResidue s L v * (firstOverlap v.2)^2

theorem first_slit (s : ℝ) : (Real.pi : ℂ)^2+(s:ℂ)^2 ∈ Complex.slitPlane := by
  apply Or.inl
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re]
  positivity

theorem groundPole_limit (s : ℝ) (L : ℂ) :
    Tendsto (groundPole s L) (𝓝 (modeReference (Real.pi : ℂ))) (𝓝 1) := by
  have hr := signedResidue_limit (L:=L) (first_slit s) (by simp)
  have ho : Tendsto (fun v : BarrierParameters => firstOverlap v.2)
      (𝓝 (modeReference (Real.pi:ℂ))) (𝓝 (1/2)) :=
    firstOverlap_at_pi ▸ (firstOverlap_continuous.comp continuous_snd).continuousAt.tendsto
  simpa only [groundPole, show (2:ℂ)*2*(1/2)^2 = 1 by norm_num] using!
    ((tendsto_const_nhds (x:=(2:ℂ))).mul hr).mul (ho.pow 2)

/-- Factor relating the physical outgoing terminal data to our normalized wave. -/
def normalization (σ k L : ℂ) : ℂ :=
  2*σ*scaledBarrierRoot σ k*k*Complex.exp (-(scaledBarrierRoot σ k/σ*L))

theorem physical_terminal_data {σ k : ℂ} (s L : ℂ) (hσ : σ ≠ 0)
    (hr : scaledBarrierRoot σ k ≠ 0) (hr1 : scaledBarrierRoot σ k+1 ≠ 0) :
    let v : BarrierParameters := ((σ, Complex.exp (-2*L/σ)), k)
    let K := scaledBarrierRoot σ k/σ
    waveA s L v = normalization σ k L * interfaceValue (exterior s k) K L ∧
    -k * waveB s L v = normalization σ k L * interfaceSlope (exterior s k) K L := by
  let r := scaledBarrierRoot σ k
  let p := exterior s k
  have hr' : r ≠ 0 := hr
  have hK : r/σ ≠ 0 := div_ne_zero hr' hσ
  let K := r/σ
  have hK' : K ≠ 0 := hK
  have hexp : Complex.exp (-2*L/σ)*Complex.exp (2*L*σ*k^2/(r+1)) =
      Complex.exp (-(K*L))*Complex.exp (-(K*L)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hc : σ*k^2/(r+1) = (1-r)/σ := by
      apply (div_eq_div_iff hr1 hσ).2
      linear_combination (scaledBarrierRoot_sq σ k)
    rw [show 2*L*σ*k^2/(r+1) = 2*L*(σ*k^2/(r+1)) by ring,hc]
    dsimp [K]
    ring
  have he : Complex.exp (-(K*L))*Complex.exp (K*L) = 1 := by
    rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  change σ*k*((r-Complex.I*σ*p)+(r+Complex.I*σ*p)*
        (Complex.exp (-2*L/σ)*Complex.exp (2*L*σ*k^2/(r+1)))) =
      (2*σ*r*k*Complex.exp (-(K*L)))*interfaceValue p K L ∧
    -k*(r*((r-Complex.I*σ*p)-(r+Complex.I*σ*p)*
        (Complex.exp (-2*L/σ)*Complex.exp (2*L*σ*k^2/(r+1)))) ) =
      (2*σ*r*k*Complex.exp (-(K*L)))*interfaceSlope p K L
  rw [hexp]
  simp only [interfaceValue,interfaceSlope,sinhOverK,ite_eq_right hK',Complex.cosh,Complex.sinh]
  generalize Complex.exp (K*L)=A at he ⊢
  generalize Complex.exp (-(K*L))=B at he ⊢
  have hBn : B ≠ 0 := by intro h; simp [h] at he
  have hA : A=1/B := (eq_div_iff hBn).2 (by simpa only [mul_comm] using he)
  rw [hA]
  dsimp [K]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  constructor <;> field_simp [hσ,hr',hBn] <;> ring_nf

/-- Signed energy residue of the ordered well Green kernel. -/
def matchedGreen (s L : ℂ) (pars : ℂ × ℂ) (x y k : ℂ) : ℂ :=
  wellRegular k x * outWave s L (pars,k) y / scaledOffset s L (pars,k)

theorem kernel_energy_residue {s L : ℂ} {v : BarrierParameters} (x y : ℂ)
    (ha : AnalyticAt ℂ (scaledOffset s L) v) (hd : derivativeK s L v ≠ 0)
    (hz : scaledOffset s L v = 0) (hk : v.2 ≠ 0)
    (hw : ContinuousAt (fun k : ℂ => outWave s L (v.1,k) y) v.2) :
    Tendsto (fun k : ℂ => (v.2^2-k^2)*matchedGreen s L v.1 x y k) (𝓝[≠] v.2)
      (𝓝 (signedResidue s L v * Complex.sin (v.2*x) * Complex.sin (v.2*y))) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp (derivativeK_deriv ha)
  have hreg : ContinuousAt (fun k : ℂ => wellRegular k x) v.2 := by
    have hn := continuousAt_id.eventually_ne hk
    have hC : ContinuousAt (fun k : ℂ => Complex.sin (k*x)/k) v.2 :=
      (Complex.continuous_sin.comp (continuous_id.mul (continuous_const (y:=x)))).continuousAt.div continuousAt_id hk
    apply hC.congr_of_eventuallyEq
    filter_upwards [hn] with k hn'
    change k ≠ 0 at hn'
    simp [wellRegular,hn']
  have hnum : ContinuousAt (fun k : ℂ => -(v.2+k) * wellRegular k x * outWave s L (v.1,k) y) v.2 :=
    (((continuousAt_const.add continuousAt_id).neg.mul hreg).mul hw)
  have hh := hnum.continuousWithinAt.tendsto.div hslope hd
  have he : -(v.2+v.2) * wellRegular v.2 x * outWave s L v y / derivativeK s L v =
      signedResidue s L v * Complex.sin (v.2*x) * Complex.sin (v.2*y) := by
    rw [outWave_origin_basis,hz,zero_mul,zero_add,signedResidue,wellRegular,ite_eq_right hk]
    field_simp [hk,hd]
    ring
  rw [← he]
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with k hne
  have hkn : k-v.2 ≠ 0 := sub_ne_zero.mpr hne
  simp only [Pi.div_apply,slope_def_field]
  simp only [Prod.mk.eta,hz,sub_zero,matchedGreen]
  by_cases hz' : scaledOffset s L (v.1,k) = 0
  · simp [hz']
  field_simp [hkn,hz']
  ring

private theorem outWave_continuousAt_cut {s L : ℂ} (v : BarrierParameters) (y : ℂ)
    (ha : ContinuousAt (waveA s L) v) (hb : ContinuousAt (waveB s L) v) :
    ContinuousAt (fun k : ℂ => outWave s L (v.1,k) y) v.2 := by
  have he : ContinuousAt (fun k : ℂ => (v.1,k)) v.2 := continuousAt_const.prodMk continuousAt_id
  have hA : ContinuousAt (fun k : ℂ => waveA s L (v.1,k)) v.2 :=
    ContinuousAt.comp' (g := waveA s L) (f := fun k : ℂ => (v.1,k)) ha he
  have hB : ContinuousAt (fun k : ℂ => waveB s L (v.1,k)) v.2 :=
    ContinuousAt.comp' (g := waveB s L) (f := fun k : ℂ => (v.1,k)) hb he
  have hy : ContinuousAt (fun k : ℂ => k * (1-y)) v.2 := continuousAt_id.mul continuousAt_const
  simpa only [outWave, Pi.mul_def, Pi.add_def, Function.comp_def] using!
    (hA.mul (Complex.continuous_cos.continuousAt.comp hy)).add
      (hB.mul (Complex.continuous_sin.continuousAt.comp hy))

set_option maxHeartbeats 1800000 in
/-- Near the first box mode every scaled zero is a simple pole with the stated
bilinear kernel residue. The neighborhood is common to all spatial points. -/
theorem near_first_kernel_residue (s : ℝ) (L : ℂ) :
    ∀ᶠ v : BarrierParameters in 𝓝 (modeReference (Real.pi:ℂ)),
      scaledOffset s L v = 0 → ∀ x y : ℂ,
        Tendsto (fun k : ℂ => (v.2^2-k^2)*matchedGreen s L v.1 x y k) (𝓝[≠] v.2)
          (𝓝 (signedResidue s L v * Complex.sin (v.2*x) * Complex.sin (v.2*y))) := by
  have hsl := first_slit s
  obtain ⟨hA,hB⟩ := waveAB_analytic (L:=L) hsl
  have hdk : ∀ᶠ v : BarrierParameters in 𝓝 (modeReference (Real.pi:ℂ)), derivativeK s L v ≠ 0 :=
    (derivativeK_continuous (L:=L) hsl).eventually_ne
      (show derivativeK s L (modeReference (Real.pi:ℂ)) ≠ 0 by rw [derivativeK_base hsl]; simp)
  have hkn : ∀ᶠ v : BarrierParameters in 𝓝 (modeReference (Real.pi:ℂ)), v.2 ≠ 0 :=
    (continuous_snd : Continuous (Prod.snd : BarrierParameters → ℂ)).continuousAt.eventually_ne
      (show (modeReference (Real.pi:ℂ)).2 ≠ 0 from Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  filter_upwards [hA.eventually_analyticAt, hB.eventually_analyticAt, hdk,hkn,
    (offset_mode_analytic (ℓ:=L) hsl).eventually_analyticAt] with v ha hb hd hk hF
  intro hz x y
  exact kernel_energy_residue (s := (s : ℂ)) (L := L) (v := v) x y hF hd hz hk
    (outWave_continuousAt_cut (s := (s : ℂ)) (L := L) v y ha.continuousAt hb.continuousAt)

end ABCFormal.OffsetResidue
