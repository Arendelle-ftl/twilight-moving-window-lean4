import ABCFormal.PaperOffsetCapTested
import ABCFormal.PaperOffsetPointRemoval

/-! Limiting absorption against every measurable subset of the unit well,
including the threshold and the preparation energy. -/
noncomputable section
namespace ABCFormal.PaperOffset.CapSolve
open Set Filter MeasureTheory Complex Twilight CapWave Square MovingEvolution MovingBoundary
open scoped Topology Interval ENNReal

private theorem test_continuous {p : ℂ} {S : Set ℝ} (hS : MeasurableSet S) (sub : S ⊆ Ioc 0 1)
    {W : ℂ→ℝ→ℂ} (joint : ∀ x, ContinuousAt W.uncurry (p,x))
    (spatial : ∀ z, Continuous (W z)) :
    ContinuousAt (fun z => ∫ x in S, W z x) p := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:ℝ) 1)
    (spatial p).continuousOn
  have bound : ∀ᶠ z in 𝓝 p, ∀ x ∈ Icc (0:ℝ) 1, ‖W z x‖ < M+1 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    exact (joint x).norm.tendsto.eventually (gt_mem_nhds (show ‖W p x‖ < M+1 by linarith [hM x hx]))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M+1)
    (.of_forall fun z => (spatial z).aestronglyMeasurable)
  · filter_upwards [bound] with z hz
    filter_upwards [ae_restrict_mem (μ:=volume) hS] with x hx
    exact (hz x (Ioc_subset_Icc_self (sub hx))).le
  · exact integrableOn_const ((measure_mono sub).trans_lt measure_Ioc_lt_top).ne
  · exact .of_forall fun x => (joint x).tendsto.comp
      (tendsto_id.prodMk_nhds (tendsto_const_nhds (x:=x)))

private theorem germ_jump {s b L a h t : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (hh : 0<h) (ht : 0≤t) (disp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a)
    {P M : ℂ→ℝ→ℂ} (hp : ∀x, ContinuousAt P.uncurry ((t:ℂ),x))
    (hn : ∀x, ContinuousAt M.uncurry (-(t:ℂ),x))
    (ep : ∀p, E s a-p^2≠0 → ∀x, P p x=wellValue s b L a h p x)
    (em : ∀p, E s a-p^2≠0 → ∀x, M p x=wellValue s b L a h p x)
    (x : ℝ) : P t x-M (-(t:ℂ)) x=2*(Real.pi:ℂ)*I*t*capPointFactor s b L x a h ((t:ℂ)^2) := by
  let l := 𝓝[>] t
  have castL : Tendsto (fun r : ℝ => (r:ℂ)) l (𝓝 (t:ℂ)) :=
    (Complex.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds
  have neE : ∀ᶠ r : ℝ in l, E s a-(r:ℂ)^2≠0 := by
    by_cases same : E s a=(t:ℂ)^2
    · filter_upwards [self_mem_nhdsWithin (a:=t) (s:=Ioi t)] with r hr
      rw [same,←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (by change t<r at hr; nlinarith))
    · exact (tendsto_const_nhds.sub (castL.pow 2)).eventually_ne (sub_ne_zero.mpr same)
  have eq : (fun r : ℝ => P r x-M (-(r:ℂ)) x) =ᶠ[l] fun r : ℝ =>
      2*(Real.pi:ℂ)*I*r*capPointFactor s b L x a h ((r:ℂ)^2) := by
    filter_upwards [neE] with r nr
    rw [ep _ nr,em _ (by simpa only [neg_sq] using nr)]
    exact wellValue_jump hs hb hL hh disp hm r x nr
  have den : (h:ℂ)^2+(t:ℂ)^2≠0 := by
    rw [←ofReal_pow,←ofReal_pow,←ofReal_add]; exact ofReal_ne_zero.mpr (by positivity)
  have δ : delta s b L ((t:ℂ)^2)≠0 := by rw [←ofReal_pow]; exact delta_ne_real hs hb hL (sq_nonneg _)
  have cf : ContinuousAt (capPointFactor s b L x a h) ((t:ℂ)^2) := by
    unfold capPointFactor
    by_cases n0 : (Real.sqrt (capNormSq a h):ℂ)=0
    · simp [n0,continuousAt_const]
    · exact ((well_analytic ..).continuousAt.mul (capSpectrum_analytic hL.le den).continuousAt).div
        ((continuousAt_const.mul (delta_analytic ..).continuousAt).mul continuousAt_const)
        (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) δ) n0)
  have left := ((hp x).tendsto.comp (castL.prodMk_nhds (tendsto_const_nhds (x:=x)))).sub
    ((hn x).tendsto.comp (castL.neg.prodMk_nhds (tendsto_const_nhds (x:=x))))
  have right := (castL.const_mul (2*(Real.pi:ℂ)*I)).mul (cf.tendsto.comp (castL.pow 2))
  exact tendsto_nhds_unique (left.congr' eq) right

/-- The full Stone jump of the cap as seen by any measurable subregion of
the well. It has the rank-one density including the exterior source tail. -/
theorem tested_boundary {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (ha : 0<a) (hh : 0<h) (disp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a)
    {S : Set ℝ} (hS : MeasurableSet S) (sub : S ⊆ Ioc 0 1) {w : ℝ} (hw : 0≤w) :
    let f := vector L a h hL.le hh
    let g := indicatorConstLp 2 hS (well_test_finite sub) (1:ℂ)
    Tendsto (fun v : ℕ×ℝ => scalarJump (family s b L) 0 f g v.2 (stoneHeight v.1))
      (atTop ×ˢ 𝓝 w) (𝓝 (2*(Real.pi:ℂ)*I*((Real.sqrt w:ℂ)*∫ x in S, capPointFactor s b L x a h w))) := by
  let N := (Real.sqrt (capNormSq a h):ℂ)
  have germs (t : ℝ) : ∃ W : ℂ→ℝ→ℂ,
      (∀ x, ContinuousAt W.uncurry ((t:ℂ),x)) ∧ (∀ z, Continuous (W z)) ∧
      ∀ z, E s a-z^2≠0 → ∀x, W z x=wellValue s b L a h z x := by
    obtain ⟨Z,joint,spatial,eq⟩ := well_regularized hs hb hL ha hh disp hm t
    exact ⟨fun z x => Z z x/N, fun x => (joint x).div_const N, fun z => (spatial z).div_const N,
      fun z nz x => congrArg (·/N) (eq z nz x)⟩
  obtain ⟨P,hP,sP,eP⟩ := germs (Real.sqrt w)
  obtain ⟨M,hM,sM,eM⟩ := germs (-Real.sqrt w)
  rw [ofReal_neg] at hM
  have ht : Tendsto (fun v : ℕ×ℝ => (v.2,stoneHeight v.1)) (atTop ×ˢ 𝓝 w) (𝓝 (w,0)) :=
    tendsto_snd.prodMk_nhds (stoneHeight_zero.comp tendsto_fst)
  have side (upper : Bool) := ((momentum_continuous upper).tendsto (w,0)).comp ht
  have tp := side true
  have tm := side false
  simp only [momentum_at_nonneg _ hw,ite_true,Bool.false_eq_true,ite_false] at tp tm
  have lim := ((test_continuous hS sub hP sP).tendsto.comp tp).sub
    ((test_continuous hS sub hM sM).tendsto.comp tm)
  have observed : Tendsto (fun v : ℕ×ℝ => scalarJump (family s b L) 0 (vector L a h hL.le hh)
      (indicatorConstLp 2 hS (well_test_finite sub) (1:ℂ)) v.2 (stoneHeight v.1)) (atTop ×ˢ 𝓝 w)
      (𝓝 ((∫ x in S, P (Real.sqrt w) x)-∫ x in S, M (-(Real.sqrt w:ℂ)) x)) := by
    apply lim.congr'
    apply Filter.Eventually.of_forall
    intro v
    have diff (upper : Bool) : E s a-(momentum upper v.2 (stoneHeight v.1))^2 ≠0 := by
      intro he
      have hi := congrArg Complex.im (sub_eq_zero.mp he)
      rw [momentum_sq upper _ (stoneHeight_pos _).le] at hi
      change 0 = _ at hi
      cases upper <;> simp [energyPoint,(stoneHeight_pos _).ne'] at hi; linarith [stoneHeight_pos v.1]
    change (∫ x in S, P (momentum true v.2 (stoneHeight v.1)) x)-
      (∫ x in S, M (momentum false v.2 (stoneHeight v.1)) x) =
      scalarJump (family s b L) 0 (vector L a h hL.le hh)
        (indicatorConstLp 2 hS (well_test_finite sub) (1:ℂ)) v.2 (stoneHeight v.1)
    rw [tested_nonreal_jump hL hh disp hm hS sub _ _ (stoneHeight_pos _)]
    exact congrArg₂ (·-·) (integral_congr_ae (.of_forall (eP _ (diff true))))
      (integral_congr_ae (.of_forall (eM _ (diff false))))
  have iP := (sP (Real.sqrt w)).continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  have iM := (sM (-(Real.sqrt w:ℂ))).continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  have sc : S ⊆ Icc 0 1 := sub.trans Ioc_subset_Icc_self
  have J : (∫ x in S, P (Real.sqrt w) x)-(∫ x in S, M (-(Real.sqrt w:ℂ)) x) =
      2*(Real.pi:ℂ)*I*((Real.sqrt w:ℂ)*∫ x in S, capPointFactor s b L x a h w) := by
    rw [←integral_sub (iP.mono_set sc) (iM.mono_set sc),←mul_assoc,←integral_const_mul]
    apply integral_congr_ae (.of_forall fun x => ?_)
    simpa only [←ofReal_pow,Real.sq_sqrt hw] using
      germ_jump hs hb hL hh (Real.sqrt_nonneg w) disp hm hP hM eP eM x
  simpa only [J] using observed

end ABCFormal.PaperOffset.CapSolve
