import ABCFormal.CapSurvivalTwilight
import ABCFormal.SquareJump

/-! Signed scalar energy residue of the normalized full cap continuation.
The jump includes both spatial slots through the twice-projected spectrum. -/
noncomputable section
namespace ABCFormal.CapWave
open Set Filter MeasureTheory Twilight Complex Square OffsetResidue OffsetResult OffsetBranch
open scoped Topology

/-- The jump of the scalar Green matrix element has the density normalization
2πi dP/dE. The energy relative to the exterior floor is k²+s². -/
def capJump (s b L a K : ℝ) (k : ℂ) :=
  2*(Real.pi:ℂ)*I*exterior s k*capSurvivalFactor s b L a K (k^2+(s:ℂ)^2)

private theorem energy_laurent {F J : ℂ→ℂ} {k d : ℂ}
    (hd : d≠0) (hF : HasDerivAt F d k) (hz : F k=0) (hJ : ContinuousAt J k) :
    Tendsto (fun t : ℂ => (k^2-t^2)*(J t/F t)) (𝓝[≠] k) (𝓝 (-2*k*J k/d)) := by
  have hSlope := hasDerivAt_iff_tendsto_slope.mp hF
  have ht : Tendsto (fun t : ℂ => -(k+t)*J t) (𝓝[≠] k) (𝓝 (-(k+k)*J k)) := by
    exact ((continuousAt_const.add continuousAt_id).neg.mul hJ).continuousWithinAt.tendsto
  have hh := ht.div hSlope hd
  rw [show -(k+k)*J k/d= -2*k*J k/d by ring] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t hn
  have hs := sub_ne_zero.mpr hn
  simp only [Pi.div_apply,slope_def_field,hz,sub_zero]
  by_cases he : F t=0
  · simp [he]
  field_simp [hs,he]; ring

private theorem cancel_exit_wave (p u D S C : ℂ) (hp : p≠0) (hu : u≠0) :
    2*I*p*(D*u)*S^2/(2*I*p*u*C) = D*S^2/C := by
  rw [div_mul_eq_div_div]
  apply congrArg (fun a : ℂ => a/C)
  field_simp [hp,hu,I_ne_zero]

private theorem normalize_jump (P p S C N O H : ℂ) (hn : N ≠ 0) (hP : P ≠ 0) :
    2*P*I*p*(S^2/(P*(O*H)*C)) = (2*I*p*N*S^2/(H*C))/(N*O) := by
  by_cases hO : O=0
  · simp [hO]
  by_cases hH : H=0
  · simp [hH]
  by_cases hC : C=0
  · simp [hC]
  field_simp [hn,hP,hO,hH,hC]

private theorem energy_residue_normalization (k D S C E : ℂ) :
    -2*k*(D*S^2/C)/E = -2*k*D*S^2/(E*C) := by
  rw [div_mul_eq_div_div]
  ring

set_option maxHeartbeats 900000 in
theorem capJump_energy_residue {s b L a K : ℝ} {k : ℂ} {N : ℂ→ℂ}
    (hL : 0≤L) (_hk : k≠0) (hF : AnalyticAt ℂ (scaledOffset s L) (parameters s L b k))
    (hd : derivativeK s L (parameters s L b k)≠0) (hz : scaledOffset s L (parameters s L b k)=0)
    (hsl : k^2+(s:ℂ)^2∈Complex.slitPlane) (hK : |(exterior s k).im|<K)
    (hn : 0≤capNormSq a K) (hN : ContinuousAt N k) (hN0 : N k≠0)
    (hw : ∀ᶠ t in 𝓝 k, scaledOffset s L (parameters s L b t)=N t*(V s b L (t^2+(s:ℂ)^2)-
      I*exterior s t*U s b L (t^2+(s:ℂ)^2)))
    (hexit : N k=k*waveSin s L (parameters s L b k)*U s b L (k^2+(s:ℂ)^2)) :
    Tendsto (fun t : ℂ => (k^2-t^2)*capJump s b L a K t) (𝓝[≠] k)
      (𝓝 (-2*k*(k*waveSin s L (parameters s L b k))*capSpectrum s b L a K (k^2+(s:ℂ)^2)^2 /
        (derivativeK s L (parameters s L b k)*(capNormSq a K:ℂ)))) := by
  let z := fun t : ℂ => t^2+(s:ℂ)^2
  let p := exterior (s:ℂ)
  let u := fun t => U s b L (z t)
  let v := fun t => V s b L (z t)
  let S := fun t => capSpectrum s b L a K (z t)
  let F := fun t => scaledOffset s L (parameters s L b t)
  let D := k*waveSin s L (parameters s L b k)
  let H := fun t => v t+I*p t*u t
  let J := fun t => 2*I*p t*N t*S t^2 / (H t * (capNormSq a K:ℂ))
  have hc : Continuous z := by unfold z;fun_prop
  have hpc : ContinuousAt p k := (((analyticAt_id.pow 2).add analyticAt_const).cpow analyticAt_const hsl).continuousAt
  have hzK : (K:ℂ)^2+z k≠0 := by
    have hs := abs_lt.mp hK
    have he : (K:ℂ)^2+z k=((K:ℂ)-I*p k)*((K:ℂ)+I*p k) := by
      have e := exterior_sq (s:ℂ) k
      dsimp only [p,z];rw [←e]; linear_combination (exterior s k)^2*I_sq
    rw [he]; apply mul_ne_zero <;> intro h
    · have e := congrArg Complex.re h; simp [p] at e; linarith [hs.1]
    · have e := congrArg Complex.re h; simp [p] at e; linarith [hs.2]
  have hsC : ContinuousAt S k := (capSpectrum_analytic (s:=s) (b:=b) (a:=a) hL hzK).continuousAt.comp hc.continuousAt
  have hwC (r x : ℝ) := (well_analytic r x (z k)).continuousAt.comp hc.continuousAt
  have hDC (r x : ℝ) := (wellD_analytic r x (z k)).continuousAt.comp hc.continuousAt
  have huC : ContinuousAt u k := (hDC b L).mul (hwC s 1) |>.add ((hwC b L).mul (hDC s 1))
  have hvC : ContinuousAt v k := ((((continuousAt_const.sub hc.continuousAt).mul (hwC b L)).mul (hwC s 1))).add
    ((hDC b L).mul (hDC s 1))
  have hHc : ContinuousAt H k := hvC.add ((continuousAt_const.mul hpc).mul huC)
  have h0 := hw.self_of_nhds
  change F k=N k*(v k-I*p k*u k) at h0
  rw [show F k=0 from hz] at h0
  have hplus := (mul_eq_zero.mp h0.symm).resolve_left hN0
  have hup : u k≠0 := fun hu => hN0 (by simpa only [hu,mul_zero] using (show N k=D*u k from hexit))
  have hpz : p k≠0 := by
    intro hp
    have hs := exterior_sq (s:ℂ) k
    change p k^2=z k at hs
    rw [hp,zero_pow (by decide : 2≠0)] at hs
    exact Complex.slitPlane_ne_zero hsl hs.symm
  have hH : H k=2*I*p k*u k := by dsimp [H]; linear_combination hplus
  have hH0 : H k≠0 := by rw [hH];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hpz) hup
  have hJC : ContinuousAt J k := by
    change ContinuousAt (fun t => 2*I*p t*N t*S t^2/(H t*(capNormSq a K:ℂ))) k
    simp_rw [div_mul_eq_div_div]
    exact (((((continuousAt_const.mul hpc).mul hN).mul (hsC.pow 2)).div hHc hH0).div_const _)
  have hJval : J k = D*S k^2 / (capNormSq a K:ℂ) := by
    dsimp only [J]
    rw [hH,show N k=D*u k from hexit]
    exact cancel_exit_wave (p k) (u k) D (S k) _ hpz hup
  have hJrep : ∀ᶠ t in 𝓝 k, capJump s b L a K t=J t/F t := by
    filter_upwards [hw,hN.eventually_ne hN0] with t he hnz
    have hm := determinant_pair s b L (exterior_sq (s:ℂ) t)
    change (v t-I*p t*u t)*H t=delta s b L (z t) at hm
    have hcN : ((Real.sqrt (capNormSq a K):ℝ):ℂ)^2=(capNormSq a K:ℂ) := by exact_mod_cast Real.sq_sqrt hn
    change 2*(Real.pi:ℂ)*I*p t*(S t^2/((Real.pi:ℂ)*delta s b L (z t)*_))=_
    rw [←hm,hcN]
    change _=(2*I*p t*N t*S t^2/(H t*(capNormSq a K:ℂ)))/F t
    rw [show F t=N t*(v t-I*p t*u t) from he]
    exact normalize_jump _ (p t) (S t) _ (N t) (v t-I*p t*u t) (H t)
      hnz (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hder : HasDerivAt F (derivativeK s L (parameters s L b k)) k :=
    derivativeK_deriv (s:=(s:ℂ)) (L:=(L:ℂ)) (v:=parameters s L b k) hF
  have hlim := energy_laurent (F:=F) (J:=J) (k:=k) hd hder hz hJC
  rw [hJval] at hlim
  have heq : (fun t : ℂ => (k^2-t^2)*(J t/F t)) =ᶠ[𝓝[≠] k] (fun t => (k^2-t^2)*capJump s b L a K t) :=
    (hJrep.filter_mono nhdsWithin_le_nhds).mono (fun t ht => congrArg (fun c : ℂ => (k^2-t^2)*c) ht.symm)
  rw [energy_residue_normalization] at hlim
  exact hlim.congr' heq

end ABCFormal.CapWave
