import ABCFormal.PaperOffsetBoxStone
import ABCFormal.PaperOffsetCapPole
import ABCFormal.AnalyticTransfer
import Mathlib.Analysis.Meromorphic.Basic

/-! Identification of the scaled outgoing boxed Green function with the same
scalar resolvent as the Stone density, including its signed energy residue. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Complex Filter Set MeasureTheory Twilight Square CapWave OffsetBranch OffsetResult OffsetResidue
open MovingEvolution
open scoped Topology Interval

/-- Continued canonical boxed scalar as a function of exterior momentum. -/
def boxedScalar (s b L : ℝ) (p : ℂ) : ℂ :=
  boxIntegral s (p^2) (outgoingSlope s b L (p^2) p)

theorem boxedScalar_resolvent {s b L : ℝ} (hL : 0<L) {p : ℂ}
    (hp : 0<p.im) (hz : (p^2).im≠0) :
    @inner ℂ _ _ boxVec (halfLineResolvent (offsetFamily s b L) 0 (p^2) hz boxVec) =
      boxedScalar s b L p := boxed_nonreal_matrix hL hp hz

set_option maxHeartbeats 1100000 in
private theorem boxed_regular_part_analytic (s : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun w => boxIntegral s w 0) z := by
  let f (w : ℂ) (x y : ℝ) := sineWeight x *
    (well s (min x y) w * wellD s (max x y) w) * sineWeight y
  let X := fun v : (ℂ × ℝ) × ℝ => v.1.2
  let Y := fun v : (ℂ × ℝ) × ℝ => v.2
  let Z := fun v : (ℂ × ℝ) × ℝ => v.1.1
  have cx : Continuous X := continuous_snd.comp continuous_fst
  have cy : Continuous Y := continuous_snd
  have cz : Continuous Z := continuous_fst.comp continuous_fst
  have sw : Continuous sineWeight := by unfold sineWeight; fun_prop
  have hc : Continuous (fun v : (ℂ × ℝ) × ℝ => f v.1.1 v.1.2 v.2) :=
    ((sw.comp cx).mul (((well_joint s).1.comp (cz.prodMk (cx.min cy))).mul
      ((well_joint s).2.comp (cz.prodMk (cx.max cy))))).mul (sw.comp cy)
  have hinner (x : ℝ) (w : ℂ) : AnalyticAt ℂ (fun t => ∫ y in (0:ℝ)..1, f t x y) w := by
    apply analytic_integral_positive (f:=fun t y => f t x y) _ _ _ zero_le_one
    · let project := fun v : ℂ × ℝ => ((v.1,x),v.2)
      have cp : Continuous project :=
        ((continuous_fst : Continuous (Prod.fst : ℂ×ℝ→ℂ)).prodMk
          (continuous_const (y:=x))).prodMk continuous_snd
      exact Continuous.comp (f:=project) (g:=fun v : (ℂ×ℝ)×ℝ => f v.1.1 v.1.2 v.2) hc cp
    · intro y t
      exact (analyticAt_const (v:=sineWeight x) |>.mul
        ((well_analytic s (min x y) t).mul (wellD_analytic s (max x y) t))).mul
        (analyticAt_const (v:=sineWeight y))
  have hout := analytic_integral_positive
    (f:=fun t x => ∫ y in (0:ℝ)..1, f t x y)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1)
    hinner z zero_le_one
  simpa only [boxIntegral,zero_mul,add_zero,f,Pi.mul_def] using! (analyticAt_const (v:=(2:ℂ))).mul hout

/-- The positive- and negative-imaginary outgoing momenta belong to a single
meromorphic continuation of the physical boxed scalar. -/
theorem boxedScalar_meromorphic (s b L : ℝ) (p : ℂ) : MeromorphicAt (boxedScalar s b L) p := by
  have sq : AnalyticAt ℂ (fun t : ℂ => t^2) p := analyticAt_id.pow 2
  have ip : AnalyticAt ℂ (fun t : ℂ => I*t) p := analyticAt_const.mul analyticAt_id
  have u : AnalyticAt ℂ (U s b L) (p^2) :=
    ((wellD_analytic ..).mul (well_analytic ..)).add ((well_analytic ..).mul (wellD_analytic ..))
  have v : AnalyticAt ℂ (V s b L) (p^2) :=
    (((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)).mul (well_analytic ..)).add
      ((wellD_analytic ..).mul (wellD_analytic ..))
  have u' : AnalyticAt ℂ (thetaExit s b L) (p^2) :=
    ((wellD_analytic ..).mul (wellD_analytic ..)).add
      ((well_analytic ..).mul ((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)))
  have v' : AnalyticAt ℂ (thetaSlope s b L) (p^2) :=
    (((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)).mul (wellD_analytic ..)).add
      ((wellD_analytic ..).mul ((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)))
  have slope : MeromorphicAt (fun t : ℂ => outgoingSlope s b L (t^2) t) p :=
    ((ip.mul (u'.comp (f:=fun t : ℂ => t^2) sq)).sub (v'.comp (f:=fun t : ℂ => t^2) sq)).meromorphicAt.div
      ((v.comp (f:=fun t : ℂ => t^2) sq).sub (ip.mul (u.comp (f:=fun t : ℂ => t^2) sq))).meromorphicAt
  have reg := ((boxed_regular_part_analytic s _).comp (f:=fun t : ℂ => t^2) sq).meromorphicAt
  have overlap := (((modeOverlap_analytic_all s _).comp (f:=fun t : ℂ => t^2) sq).pow 2).meromorphicAt
  apply (reg.add (((analyticAt_const (𝕜:=ℂ) (x:=p) (v:=(2:ℂ))).meromorphicAt.mul slope).mul overlap)).congr
  filter_upwards with t
  have h := boxIntegral_sub s (t^2) (outgoingSlope s b L (t^2) t) 0
  simp only [sub_zero] at h
  change boxIntegral s (t^2) 0 + 2 * outgoingSlope s b L (t^2) t * modeOverlap s (t^2)^2 = boxIntegral s (t^2) _
  linear_combination -h

set_option maxHeartbeats 900000 in
/-- The two normalizations of the outgoing wave cancel in the ordered kernel.
The compact box weights carry exactly the two factors of √2. -/
theorem boxedScalar_eq_projected {s b L : ℝ} {k : ℂ} (hq : 0<capHeight s b) (hk : k≠0)
    (hr : scaledBarrierRoot (parameters s L b k).1.1 k ≠ 0)
    (hr1 : scaledBarrierRoot (parameters s L b k).1.1 k + 1 ≠ 0)
    (hw : V s b L (k^2+(s:ℂ)^2) - I*exterior s k * U s b L (k^2+(s:ℂ)^2) ≠ 0) :
    boxedScalar s b L (exterior s k) = projectedGreen s L (parameters s L b k).1 k := by
  let v := parameters s L b k
  let z := k^2+(s:ℂ)^2
  let p := exterior (s:ℂ) k
  let F := scaledOffset s L v
  let D := k*waveSin s L v
  let N := exitWave v.1.1 (scaledBarrierRoot v.1.1 k) k L
  have hσ : v.1.1≠0 := one_div_ne_zero (ofReal_ne_zero.mpr hq.ne')
  have hN : N≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ) hr) hk) (exp_ne_zero _)
  have hf : F=N*(V s b L z-I*p*U s b L z) := jost_wall_exit hq hk hr hr1
  have hF : F≠0 := hf ▸ mul_ne_zero hN hw
  obtain ⟨hd₁,hd₂⟩ := jost_exit_data (L:=L) hq hk hr hr1
  change F*thetaExit s b L z+D*U s b L z=N at hd₁
  change F*thetaSlope s b L z+D*V s b L z=N*(I*p) at hd₂
  have hd : D*(V s b L z-I*p*U s b L z)=
      F*(I*p*thetaExit s b L z-thetaSlope s b L z) := by linear_combination hd₂ - I*p*hd₁
  have hm : outgoingSlope s b L z p = D/F := by
    unfold outgoingSlope
    apply (div_eq_div_iff hw hF).mpr
    linear_combination -hd
  have hz : k^2=z-(s:ℂ)^2 := by dsimp [z]; ring
  have hW (x : ℝ) : sineWeight x=sineModeFunction 0 x := by simp [sineWeight,sineModeFunction]
  unfold boxedScalar
  rw [exterior_sq]
  change boxIntegral s z (outgoingSlope s b L z p)=_
  rw [hm]
  change 2*(∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1,
    sineWeight x * (well s (min x y) z * (wellD s (max x y) z + D/F*well s (max x y) z)) * sineWeight y) =
    2*(∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, sineModeFunction 0 x*sineModeFunction 0 y*
      matchedGreen s L v.1 (min x y:ℝ) (max x y:ℝ) k)
  apply congrArg (fun c : ℂ => 2*c)
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  simp only [hW,well_eq_sin hz hk]
  rw [wellD_eq_cos]
  simp only [matchedGreen,outWave_origin_basis,wellRegular,ite_eq_right hk]
  change _ = _ * (sin _ / k * (F * _ + waveSin s L v * _) / F)
  dsimp only [D]
  field_simp [hk,hF]

/-- The signed residue on every first-mode branch used in the envelope theorem
is the outgoing scalar residue of the boxed physical resolvent. -/
theorem boxed_signed_residue_on_first_branch {s L : ℝ} (hs : 0≤s) (hL : 0<L)
    {k : ℝ → ℂ} (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ)))
    (hres : ∀ᶠ b : ℝ in atTop, let v := parameters s L b (k b)
      Tendsto (fun j : ℂ => ((k b)^2-j^2)*projectedGreen s L v.1 j)
        (𝓝[≠] k b) (𝓝 (groundPole s L v))) :
    ∀ᶠ b in atTop, Tendsto (fun j : ℂ => ((k b)^2-j^2)*boxedScalar s b L (exterior s j))
      (𝓝[≠] k b) (𝓝 (groundPole s L (parameters s L b (k b)))) := by
  let v := fun b : ℝ => parameters s L b (k b)
  let v₀ := modeReference (Real.pi:ℂ)
  have hv : Tendsto v atTop (𝓝 v₀) :=
    ((physical_parameters_tendsto hL).comp (physical_height_tendsto s)).prodMk_nhds hk
  have hu : ContinuousAt (fun v : BarrierParameters => 1-(v.1.1*v.2)^2) v₀ := by fun_prop
  have hs₀ : 1-(v₀.1.1*v₀.2)^2 ∈ slitPlane := by simp [v₀,modeReference,slitPlane]
  have hr : ContinuousAt (fun v : BarrierParameters => scaledBarrierRoot v.1.1 v.2) v₀ :=
    hu.cpow continuousAt_const hs₀
  have hr₀ := hr.eventually_ne (by simp [v₀,modeReference] : scaledBarrierRoot v₀.1.1 v₀.2 ≠ 0)
  have hr₁ := (hr.add continuousAt_const).eventually_ne (by norm_num [v₀,modeReference] :
    scaledBarrierRoot v₀.1.1 v₀.2+1 ≠ 0)
  filter_upwards [hv.eventually (hu.eventually (isOpen_slitPlane.mem_nhds hs₀)),hv.eventually hr₀,
    hv.eventually hr₁,hk.eventually_ne (ofReal_ne_zero.mpr Real.pi_ne_zero),
    (physical_height_tendsto s).eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ),hres] with b
    hsl hr0 hr1 hkn hq hb hres
  have hcr := (analyticAt_scaledBarrierRoot_momentum hsl).continuousAt
  apply hres.congr'
  filter_upwards [CapSolve.punctured_delta hs hb hL (k b),
    (continuousAt_id.eventually_ne hkn).filter_mono nhdsWithin_le_nhds,
    (hcr.eventually_ne hr0).filter_mono nhdsWithin_le_nhds,
    ((hcr.add continuousAt_const).eventually_ne hr1).filter_mono nhdsWithin_le_nhds]
    with j hδ hj hrj h1j
  have hwall := (mul_ne_zero_iff.mp ((determinant_pair s b L (exterior_sq (s:ℂ) j)) ▸ hδ)).1
  change j≠0 at hj
  exact congrArg (fun v : ℂ => ((k b)^2-j^2)*v)
    (boxedScalar_eq_projected (k:=j) hq hj hrj h1j hwall).symm

theorem boxed_physical_pole_crossing {s L : ℝ} (hs : 0≤s) (hL : 0<L) :
    ∃ k : ℝ → ℂ, Tendsto k atTop (𝓝 (Real.pi:ℂ)) ∧
      (∀ᶠ b in atTop, Tendsto (fun j : ℂ => ((k b)^2-j^2)*boxedScalar s b L (exterior s j))
        (𝓝[≠] k b) (𝓝 (groundPole s L (parameters s L b (k b))))) ∧
      Tendsto (fun b => poleModulus s L b (k b)) atTop (𝓝 1) ∧
      Tendsto (fun b => lifetimeCount s L b (k b)/(b*L)) atTop (𝓝 10) ∧
      Tendsto (fun b => lifetimeCount s L b (k b)/(Real.sqrt (b^2-(k b^2).re-s^2)*L))
        atTop (𝓝 10) := by
  obtain ⟨k,hk,_,_,hres,_,ha,_,_,hT,_,hR,_⟩ := common_scalar_crossings hs hL
  exact ⟨k,hk,boxed_signed_residue_on_first_branch hs hL hk hres,ha,hT,hR⟩

end ABCFormal.PaperOffset
