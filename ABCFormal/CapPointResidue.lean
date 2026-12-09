import ABCFormal.CappedPole
import ABCFormal.OffsetProjection
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual point-to-capped-source Green integral. In the well the spatial
arguments must be ordered. Every source position outside the well lies to
the right of the detector. Its contribution is evaluated over the full ray. -/
noncomputable section
namespace ABCFormal.CapWave
open Set Filter MeasureTheory Twilight ABCFormal.OffsetBranch ABCFormal.OffsetResidue ABCFormal.OffsetResult
open scoped Topology

private def expIntegral (L a Kc : ℝ) (z : ℂ) : ℂ :=
  ∫ y : ℝ in (0)..L, Complex.exp (z*y)*((Real.sin a*Real.exp (-(Kc*y)):ℝ):ℂ)

private theorem expIntegral_cont (L a Kc : ℝ) : Continuous (expIntegral L a Kc) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

private theorem outside_overlap_formula (σ r k p : ℂ) (L a Kc : ℝ) (hdom : 0<Kc+p.im) :
    outsideOverlap σ r k p L a Kc =
    σ*r*k*(1-Complex.I*p/(r/σ))*expIntegral L a Kc (-(r/σ))+
    (σ*r*k*(1+Complex.I*p/(r/σ))*Complex.exp (-(r/σ*(2*L))))*expIntegral L a Kc (r/σ) +
    exitWave σ r k L*(Real.sin a*Real.exp (-(Kc*L)):ℝ)/((Kc:ℂ)-Complex.I*p) := by
  rw [outsideOverlap,exteriorIntegral_eq _ _ _ _ _ hdom]
  congr 1
  let K := r/σ
  let A := σ*r*k*(1-Complex.I*p/K)
  let B := σ*r*k*(1+Complex.I*p/K)*Complex.exp (-(K*(2*L)))
  let w := fun y : ℝ => ((Real.sin a * Real.exp (-(Kc*y)):ℝ):ℂ)
  have he (y : ℝ) : barrierWave σ r k p L y*w y =
      A*(Complex.exp ((-K)*y)*w y)+B*(Complex.exp (K*y)*w y) := by
    have hz : Complex.exp (-(K*(2*L-y))) = Complex.exp (-(K*(2*L)))*Complex.exp (K*y) := by
      rw [← Complex.exp_add]; congr 1; ring
    change σ*r*k*((1-Complex.I*p/K)*Complex.exp (-(K*y))+
      (1+Complex.I*p/K)*Complex.exp (-(K*(2*L-y))))*w y = _
    rw [hz,neg_mul]
    dsimp [A,B]; ring
  change (∫ y : ℝ in (0)..L, barrierWave σ r k p L y*w y) = _
  simp_rw [he]
  have h1 : Continuous (fun y : ℝ => A*(Complex.exp ((-K)*y)*w y)) := by dsimp [w]; fun_prop
  have h2 : Continuous (fun y : ℝ => B*(Complex.exp (K*y)*w y)) := by dsimp [w]; fun_prop
  rw [intervalIntegral.integral_add (h1.intervalIntegrable ..) (h2.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rfl

private theorem outside_point_cont {s L a Kc : ℝ} {u : ℂ × ℂ} {k : ℂ}
    (hσ : u.1≠0) (hr : scaledBarrierRoot u.1 k ≠0)
    (hsl : 1-(u.1*k)^2 ∈ Complex.slitPlane) (hsk : k^2+(s:ℂ)^2 ∈ Complex.slitPlane)
    (hdom : 0<Kc+(exterior s k).im) :
    ContinuousAt (fun t : ℂ => outsideAt s L a Kc (u,t)) k := by
  let r := scaledBarrierRoot u.1
  let p := exterior s
  let K := fun t : ℂ => r t/u.1
  have hc : ContinuousAt r k := (analyticAt_scaledBarrierRoot_momentum hsl).continuousAt
  have hp : ContinuousAt p k := (((analyticAt_id.pow 2).add analyticAt_const).cpow analyticAt_const hsk).continuousAt
  have hK : ContinuousAt K k := hc.div_const u.1
  have hKne : K k≠0 := div_ne_zero hr hσ
  have hi : ContinuousAt (fun t => Complex.I*p t/K t) k :=
    (continuousAt_const.mul hp).div hK hKne
  have hd' : ((Kc:ℂ)-Complex.I*p k)≠0 := by
    intro hh
    have hq := congrArg Complex.re hh
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.I_mul_re,sub_neg_eq_add,Complex.zero_re] at hq
    exact hdom.ne' hq
  have hind : ContinuousAt (fun z => u.1*r z*z) k := (continuousAt_const.mul hc).mul continuousAt_id
  have hN : ContinuousAt (fun z => exitWave u.1 (r z) z L) k :=
    (((continuousAt_const.mul hc).mul continuousAt_id).mul
      (Complex.continuous_exp.continuousAt.comp ((hK.mul continuousAt_const).neg)))
  have he : ∀ᶠ t : ℂ in 𝓝 k, 0<Kc+(p t).im :=
    (continuousAt_const.add (Complex.continuous_im.continuousAt.comp hp)).eventually (Ioi_mem_nhds hdom)
  have H := (((hind.mul ((continuousAt_const (y:=(1:ℂ))).sub hi)).mul ((expIntegral_cont L a Kc).continuousAt.comp hK.neg)).add
    (((hind.mul ((continuousAt_const (y:=(1:ℂ))).add hi)).mul (Complex.continuous_exp.continuousAt.comp
      ((hK.mul (continuousAt_const (y:=(2*(L:ℂ))))).neg))).mul ((expIntegral_cont L a Kc).continuousAt.comp hK))).add
    ((hN.mul (continuousAt_const (y:=((Real.sin a*Real.exp (-(Kc*L)):ℝ):ℂ)))).div
      (continuousAt_const.sub (continuousAt_const.mul hp)) hd')
  apply H.congr_of_eventuallyEq
  filter_upwards [he] with t ht
  exact outside_overlap_formula _ _ _ _ _ _ _ ht

def capPointGreen (s L a Kc x : ℝ) (u : ℂ × ℂ) (k : ℂ) : ℂ :=
  (∫ y : ℝ in (0)..1, Complex.sin ((a:ℂ)*y)*
    matchedGreen s L u (min x y:ℝ) (max x y:ℝ) k) +
  wellRegular k x * outsideAt s L a Kc (u,k)/scaledOffset s L (u,k)

private def cosPart (x a : ℝ) (k : ℂ) : ℂ :=
  ∫ y : ℝ in (0)..1, Complex.sin ((a:ℂ)*y)*Complex.sin (k*(min x y:ℝ))*Complex.cos (k*(max x y:ℝ))

private theorem cap_point_eq {s L a Kc x : ℝ} {u : ℂ × ℂ} {k : ℂ} (hk : k≠0) :
    capPointGreen s L a Kc x u k =
    (scaledOffset s L (u,k)*cosPart x a k +
      Complex.sin (k*x)*totalAtPole s L a Kc (u,k)) / (k*scaledOffset s L (u,k)) := by
  let F := scaledOffset s L (u,k)
  let H := waveSin s L (u,k)
  let A := F/(k*F)
  let D := H*Complex.sin (k*x)/(k*F)
  let f := fun y : ℝ => Complex.sin ((a:ℂ)*y)*Complex.sin (k*(min x y:ℝ))*Complex.cos (k*(max x y:ℝ))
  let g := fun y : ℝ => Complex.sin (k*y)*Complex.sin ((a:ℂ)*y)
  have e (y : ℝ) : Complex.sin ((a:ℂ)*y)*matchedGreen s L u (min x y:ℝ) (max x y:ℝ) k =
      A*f y + D*g y := by
    have hm : Complex.sin (k*(min x y:ℝ))*Complex.sin (k*(max x y:ℝ)) =
        Complex.sin (k*x)*Complex.sin (k*y) := by
      rcases le_total x y with h|h
      · rw [min_eq_left h,max_eq_right h]
      · rw [min_eq_right h,max_eq_left h,mul_comm]
    simp only [matchedGreen,wellRegular,ite_eq_right hk,outWave_origin_basis]
    change _ * (_ / k * (F * _ + H * _) / F) = _
    dsimp only [A,D,f,g]
    by_cases hF : F=0
    · simp [hF]
    field_simp [hk,hF]
    simp only [mul_comm k (y:ℂ)] at hm ⊢
    linear_combination (Complex.sin ((a:ℂ)*y)*H)*hm
  have hf : Continuous (fun y : ℝ => A*f y) := by dsimp [f]; fun_prop
  have hg : Continuous (fun y : ℝ => D*g y) := by dsimp [g]; fun_prop
  unfold capPointGreen
  simp_rw [e]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,wellRegular,ite_eq_right hk]
  change A*cosPart x a k + D*twoSines k a + _ = _
  unfold totalAtPole
  dsimp only [A,D,F,H]
  ring

theorem cap_point_energy_residue {s L a Kc x : ℝ} {v : BarrierParameters}
    (hF : AnalyticAt ℂ (scaledOffset s L) v) (hd : derivativeK s L v ≠0)
    (hz : scaledOffset s L v=0) (hk : v.2≠0)
    (hH : ContinuousAt (fun t : ℂ => waveSin s L (v.1,t)) v.2)
    (hσ : v.1.1≠0) (hr : scaledBarrierRoot v.1.1 v.2≠0)
    (hsl : 1-(v.1.1*v.2)^2 ∈ Complex.slitPlane) (hsk : v.2^2+(s:ℂ)^2 ∈ Complex.slitPlane)
    (hdom : 0<Kc+(exterior s v.2).im) :
    Tendsto (fun t : ℂ => (v.2^2-t^2)*capPointGreen s L a Kc x v.1 t) (𝓝[≠]v.2)
      (𝓝 (-2*Complex.sin (v.2*x)*totalAtPole s L a Kc v / derivativeK s L v)) := by
  have hc : Continuous (cosPart x a) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'; fun_prop
  have hcontF : ContinuousAt (fun t : ℂ => scaledOffset s L (v.1,t)) v.2 :=
    (derivativeK_deriv hF).continuousAt
  have ha : ContinuousAt (fun t : ℂ => twoSines t a) v.2 :=
    (twoSines_continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hJ : ContinuousAt (fun t : ℂ => totalAtPole s L a Kc (v.1,t)) v.2 :=
    (hH.mul ha).add (outside_point_cont hσ hr hsl hsk hdom)
  let F := fun t : ℂ => scaledOffset s L (v.1,t)
  let R := fun t : ℂ => F t*cosPart x a t + Complex.sin (t*x)*totalAtPole s L a Kc (v.1,t)
  have hsin : ContinuousAt (fun t : ℂ => Complex.sin (t*x)) v.2 :=
    Complex.continuous_sin.continuousAt.comp' (continuousAt_id.mul continuousAt_const)
  have h₁ : ContinuousAt (fun t : ℂ => F t*cosPart x a t) v.2 := hcontF.mul hc.continuousAt
  have h₂ : ContinuousAt (fun t : ℂ => Complex.sin (t*x)*totalAtPole s L a Kc (v.1,t)) v.2 := hsin.mul hJ
  have hR : ContinuousAt R v.2 := h₁.add h₂
  have hrat (k : ℂ) (hn : k ≠ 0) : capPointGreen s L a Kc x v.1 k = 1*R k/(k*F k) := by
    rw [one_mul]
    exact cap_point_eq (s:=s) (L:=L) (a:=a) (Kc:=Kc) (x:=x) (u:=v.1) hn
  have H := residue_of_slope F R (capPointGreen s L a Kc x v.1) v.2 (derivativeK s L v) 1
    hk hd hz (derivativeK_deriv (s:=(s:ℂ)) (L:=(L:ℂ)) (v:=v) hF) hR hrat
  have hbase : -(v.2+v.2)*1*R v.2/(v.2*derivativeK s L v) =
      -2*Complex.sin (v.2*x)*totalAtPole s L a Kc v / derivativeK s L v := by
    simp only [R,F,Prod.mk.eta,hz,zero_mul,zero_add,mul_one]
    field_simp [hk,hd]; ring
  rw [hbase] at H
  exact H

end ABCFormal.CapWave
