import ABCFormal.CapPointResidue
import ABCFormal.OffsetPole

/-! Raising the rectangular barrier with the genuinely crest-capped initial
state. The normalization, pole overlap and zero-energy overlap all include
the tail on the exterior half-line. The detector is a fixed interior point. -/
noncomputable section
namespace ABCFormal.CapWave
open Set Filter MeasureTheory Twilight ABCFormal.OffsetBranch ABCFormal.OffsetResidue ABCFormal.OffsetResult
open scoped Topology

def pointCapPole (s L x b : ℝ) (k : ℂ) : ℂ :=
  let v := parameters s L b k
  (-2:ℂ)*Complex.sin (k*x)*totalAtPole s L (capA s b) (capK s b) v /
    (derivativeK s L v * (Real.sqrt (capNormSq (capA s b) (capK s b)):ℂ))

def capNumerator (s L x b : ℝ) : ℝ :=
  (Real.sqrt Real.pi / 2)*Square.h s x*Square.capFullOverlap s b L (capA s b) (capK s b) /
    (Real.pi*Real.sqrt (capNormSq (capA s b) (capK s b)))

theorem capNumerator_limit {L : ℝ} (hL : 0<L) (s x : ℝ) :
    Tendsto (capNumerator s L x) atTop
      (𝓝 ((Real.sqrt Real.pi/2)*Square.h s x * (Real.pi*Square.h s 1/(Real.pi^2+s^2)) /
        (Real.pi*Real.sqrt (1/2)))) := by
  have hq := physical_height_tendsto s
  have hE : ∀ᶠ b : ℝ in atTop, Real.sqrt ((capHeight s b)^2+s^2) = b := by
    filter_upwards [eventually_gt_atTop (|s|+1)] with b hb
    have hb0 : 0<b := by linarith [abs_nonneg s]
    have hbs : 0≤b^2-s^2 := by nlinarith [sq_abs s, mul_nonneg (show 0≤b-|s| by linarith) (show 0≤b+|s| by positivity)]
    rw [capHeight,Real.sq_sqrt hbs,sub_add_cancel,Real.sqrt_sq hb0.le]
  have hi := (Square.cap_ground_full_limit s hL).comp hq
  have ha : Tendsto (fun b : ℝ => Square.capFullOverlap s b L (capA s b) (capK s b)) atTop
      (𝓝 (Real.pi*Square.h s 1/(Real.pi^2+s^2))) := by
    apply hi.congr'; filter_upwards [hE] with b hb
    dsimp only [Function.comp_apply]
    change Square.capFullOverlap s (Real.sqrt ((capHeight s b)^2+s^2)) L _ _ = _
    rw [hb]
    rfl
  exact (tendsto_const_nhds.mul ha).div
    (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp (capNormSq_limit s))) (by positivity)

theorem pointCapPole_limit {s L x : ℝ} (hL : 0<L) {k : ℝ→ℂ} (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ))) :
    Tendsto (fun b : ℝ => pointCapPole s L x b (k b)) atTop
      (𝓝 (Complex.sin ((Real.pi:ℂ)*x)/(Real.sqrt (1/2:ℝ):ℂ))) := by
  let v := fun b : ℝ => parameters s L b (k b)
  have hv : Tendsto v atTop (𝓝 (modeReference (Real.pi:ℂ))) :=
    ((physical_parameters_tendsto hL).comp (physical_height_tendsto s)).prodMk_nhds hk
  have hH := (waveSin_continuous (L:=(L:ℂ)) (first_slit s)).tendsto.comp hv
  simp only [waveSin_base,Complex.cos_pi,neg_neg] at hH
  have hD := (derivativeK_continuous (L:=(L:ℂ)) (first_slit s)).tendsto.comp hv
  rw [derivativeK_base (first_slit s),Complex.cos_pi] at hD
  have ha := Complex.continuous_ofReal.continuousAt.tendsto.comp (cap_parameters_limit s).1
  have ht := twoSines_continuous.continuousAt.tendsto.comp (hk.prodMk_nhds ha)
  change Tendsto (fun b => twoSines (k b) (capA s b)) atTop (𝓝 (twoSines Real.pi Real.pi)) at ht
  rw [twoSines_pi] at ht
  have hi := (hH.mul ht).add (physical_outside_vanish (s:=s) hL hk)
  have hn := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_sqrt.continuousAt.tendsto.comp (capNormSq_limit s))
  have hs := Complex.continuous_sin.continuousAt.tendsto.comp (hk.mul_const (x:ℂ))
  have HH := (((tendsto_const_nhds (x:=(-2:ℂ))).mul hs).mul hi).div (hD.mul hn)
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by positivity)))
  convert HH using 1
  congr 1
  ring_nf

private theorem eventual_cap_source_residue {s L x : ℝ} (hL : 0<L) {k : ℝ→ℂ}
    (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ)))
    (hz : ∀ᶠ b in atTop, scaledOffset s L (parameters s L b (k b))=0) :
    ∀ᶠ b : ℝ in atTop,
      let u := (parameters s L b (k b)).1
      let a := capA s b
      let Kc := capK s b
      Tendsto (fun t : ℂ => (k b^2-t^2)*capPointGreen s L a Kc x u t /
        (Real.sqrt (capNormSq a Kc):ℂ)) (𝓝[≠](k b)) (𝓝 (pointCapPole s L x b (k b))) := by
  let v := fun b : ℝ => parameters s L b (k b)
  let hslit : (Real.pi:ℂ)^2+(s:ℂ)^2 ∈ Complex.slitPlane := first_slit s
  have hv : Tendsto v atTop (𝓝 (modeReference (Real.pi:ℂ))) :=
    ((physical_parameters_tendsto hL).comp (physical_height_tendsto s)).prodMk_nhds hk
  have ha := (offset_mode_analytic (ℓ:=(L:ℂ)) hslit).eventually_analyticAt
  have hd := (derivativeK_continuous (L:=(L:ℂ)) hslit).eventually_ne
    (show derivativeK s L (modeReference (Real.pi:ℂ))≠0 by rw [derivativeK_base hslit]; simp)
  obtain ⟨hA,hB⟩ := waveAB_analytic (L:=(L:ℂ)) hslit
  have hu : ContinuousAt (fun v : BarrierParameters => 1-(v.1.1*v.2)^2) (modeReference (Real.pi:ℂ)) := by fun_prop
  have hroot : ∀ᶠ v : BarrierParameters in 𝓝 (modeReference (Real.pi:ℂ)),
      1-(v.1.1*v.2)^2 ∈ Complex.slitPlane :=
    hu.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [modeReference,Complex.slitPlane]))
  have hr : ContinuousAt (fun v : BarrierParameters => scaledBarrierRoot v.1.1 v.2) (modeReference (Real.pi:ℂ)) :=
    hu.cpow continuousAt_const (by simp [modeReference,Complex.slitPlane])
  have hrn := hr.eventually_ne (by simp [modeReference] :
    scaledBarrierRoot (modeReference (Real.pi:ℂ)).1.1 (modeReference (Real.pi:ℂ)).2≠0)
  have hsk := ((hk.pow 2).add_const ((s:ℂ)^2)).eventually (Complex.isOpen_slitPlane.mem_nhds hslit)
  have hp : Tendsto (fun b => exterior s (k b)) atTop (𝓝 (exterior s (Real.pi:ℂ))) :=
    (((analyticAt_id.pow 2).add analyticAt_const).cpow analyticAt_const hslit).continuousAt.tendsto.comp hk
  have hdom := ((cap_parameters_limit s).2.atTop_add (Complex.continuous_im.continuousAt.tendsto.comp hp)).eventually_gt_atTop 0
  have hk0 := hk.eventually_ne (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hq := (physical_height_tendsto s).eventually_gt_atTop 0
  filter_upwards [hv.eventually ha,hv.eventually hd,hv.eventually hA.eventually_analyticAt,
    hv.eventually hB.eventually_analyticAt,hv.eventually hroot,hv.eventually hrn,hsk,hdom,hk0,hq,hz]
    with b hFa hDa aA aB hS1 hr1 hS2 hdm hkn hqn hzero
  let u := (v b).1
  have hH : ContinuousAt (fun t : ℂ => waveSin s L (u,t)) (k b) :=
    waveSin_cut_continuous (s:ℂ) (L:ℂ) (v b) aA.continuousAt aB.continuousAt
  have hσ : (v b).1.1≠0 := one_div_ne_zero (Complex.ofReal_ne_zero.mpr hqn.ne')
  have h := cap_point_energy_residue (v:=v b) (x:=x) (a:=capA s b) hFa hDa hzero hkn hH hσ hr1 hS1 hS2 hdm
  simpa only [pointCapPole, v, div_div] using!
    h.div_const ((Real.sqrt (capNormSq (capA s b) (capK s b))):ℂ)

/-- A and B, normalized full capped first state and any fixed interior detector.
Both the signed pole coefficient and the threshold coefficient are physical
spatial overlaps of that preparation, including the semi-infinite exterior. -/
theorem capped_point_envelope_ten {s L x : ℝ} (hs : 0≤s) (hL : 0<L) (hx : 0<x) (hx' : x<1) :
    ∃ k : ℝ→ℂ, Tendsto k atTop (𝓝 (Real.pi:ℂ)) ∧
      (∀ᶠ b : ℝ in atTop,
        let u := (parameters s L b (k b)).1
        let a := capA s b
        let Kc := capK s b
        Tendsto (fun t : ℂ => (k b^2-t^2)*capPointGreen s L a Kc x u t /
          (Real.sqrt (capNormSq a Kc):ℂ)) (𝓝[≠](k b)) (𝓝 (pointCapPole s L x b (k b)))) ∧
      Tendsto (fun b : ℝ => Action.lateRoot (Action.balanceData ‖pointCapPole s L x b (k b)‖
        (Square.tail s b L (capNumerator s L x b)) (outgoingEnergyWidth (k b)))/(b*L)) atTop (𝓝 10) := by
  obtain ⟨k,p,hk,hp,hdisp,hpdef,hscaled,hz⟩ := exists_physical_offset_ground s L hL
  have hN := capNumerator_limit hL s x
  have hpN : 0 < (Real.sqrt Real.pi/2)*Square.h s x*(Real.pi*Square.h s 1/(Real.pi^2+s^2))/
      (Real.pi*Real.sqrt (1/2)) := by
    have h1 := Square.h_pos hs (by norm_num : 0<(1:ℝ))
    have h2 := Square.h_pos hs hx
    positivity
  have hsin : Complex.sin ((Real.pi:ℂ)*x)≠0 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by simpa using mul_lt_mul_of_pos_left hx' Real.pi_pos)).ne'
  have hpos := norm_pos_iff.mpr (div_ne_zero hsin (Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt (1/2:ℝ)≠0)))
  have ha := ((pointCapPole_limit (s:=s) (x:=x) hL hk).norm).div hN hpN.ne'
  have ht := OffsetPole.first_twilight_of_matching hs hL (by norm_num : 0<(1:ℝ)) (div_pos hpos hpN)
    (by positivity : 0<Real.sqrt (Real.pi^2+s^2)) ha hk hp (Filter.Eventually.of_forall hdisp) hz
  refine ⟨k,hk,eventual_cap_source_residue hL hk hscaled,?_⟩
  apply ht.congr'
  filter_upwards with b
  dsimp only [Pi.div_apply,Action.balanceData,Square.tail,Function.comp_apply]
  rw [show ‖pointCapPole s L x b (k b)‖/capNumerator s L x b/(1/(Square.slope s b L)^2) =
    ‖pointCapPole s L x b (k b)‖ / (capNumerator s L x b / (Square.slope s b L)^2) by ring]

end ABCFormal.CapWave
