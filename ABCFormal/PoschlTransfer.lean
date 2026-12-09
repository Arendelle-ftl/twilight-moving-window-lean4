import ABCFormal.PoschlAxis
import ABCFormal.PoschlPair
import ABCFormal.CompactPrepared

/-! The entire-energy canonical transfer and outgoing Gauss series solve
the same IVP throughout the upper momentum strip. This agreement supplies
the global physical regular solution away from the threshold. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex
open scoped Topology

def scatteringPotential (g B x : ℝ) := g/Real.cosh (x-B)^2

private theorem V_cont (g B : ℝ) : Continuous (scatteringPotential g B) :=
  continuous_const.div ((Real.continuous_cosh.comp (continuous_id.sub continuous_const)).pow 2)
    (fun x => pow_ne_zero 2 (Real.cosh_pos (x-B)).ne')

def jostTransfer (g B : ℝ) := Compact.canonicalTransfer (V_cont g B)

private theorem w_const {A f df j dj : ℝ→ℂ} (x : ℝ)
    (hf : ∀ y, HasDerivAt f (df y) y ∧ HasDerivAt df (A y*f y) y)
    (hj : ∀ y, HasDerivAt j (dj y) y ∧ HasDerivAt dj (A y*j y) y) :
    f x*dj x-df x*j x=f 0*dj 0-df 0*j 0 := by
  let W := fun y => f y*dj y-df y*j y
  have h (y : ℝ) : HasDerivAt W 0 y := (((hf y).1.mul (hj y).2).sub
    ((hf y).2.mul (hj y).1)).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x 0

private theorem jost_repr_disk {g : ℝ} (hg : 0≤g) (B x : ℝ) {p : ℂ} (hp : ‖p‖≤1/2) :
    let T := jostTransfer g B
    (rightJost g B p x,rightJostSlope g B p x) =
    (T.c (p^2) x*rightJost g B p 0 + T.s (p^2) x*rightJostSlope g B p 0,
      T.dc (p^2) x*rightJost g B p 0 + T.ds (p^2) x*rightJostSlope g B p 0) := by
  let T := jostTransfer g B
  let J := rightJost g B p
  let D := rightJostSlope g B p
  let A := fun y => (scatteringPotential g B y:ℂ)-p^2
  have hj (y : ℝ) : HasDerivAt J (D y) y ∧ HasDerivAt D (A y*J y) y :=
    ⟨rightJost_hasDerivAt hg hp B y,rightJostSlope_hasDerivAt hg hp B y⟩
  have hs := w_const x (A:=A) (fun y => ⟨(T.ode (p^2) y).1,(T.ode (p^2) y).2.1⟩) hj
  have hc := w_const x (A:=A) (fun y => (T.ode (p^2) y).2.2) hj
  obtain ⟨h0,h1,h2,h3⟩ := T.initial (p^2)
  simp only [h0,h1,h2,h3,zero_mul,one_mul,sub_zero,zero_sub] at hs hc
  have hW := T.wronskian (p^2) x
  change (J x,D x)=_
  apply Prod.ext
  · change J x=T.c (p^2) x*J 0+T.s (p^2) x*D 0
    linear_combination T.s (p^2) x*hc-T.c (p^2) x*hs-J x*hW
  · change D x=T.dc (p^2) x*J 0+T.ds (p^2) x*D 0
    linear_combination T.ds (p^2) x*hc-T.dc (p^2) x*hs-D x*hW

theorem jost_repr_strip {g : ℝ} (hg : 0≤g) (B x : ℝ) {p : ℂ} (hp : -(1/2:ℝ)<p.im) :
    let T := jostTransfer g B
    (rightJost g B p x,rightJostSlope g B p x) =
    (T.c (p^2) x*rightJost g B p 0 + T.s (p^2) x*rightJostSlope g B p 0,
      T.dc (p^2) x*rightJost g B p 0 + T.ds (p^2) x*rightJostSlope g B p 0) := by
  let T := jostTransfer g B
  let F := fun p => (rightJost g B p x,rightJostSlope g B p x)
  let H := fun p : ℂ => (T.c (p^2) x*rightJost g B p 0 + T.s (p^2) x*rightJostSlope g B p 0,
      T.dc (p^2) x*rightJost g B p 0 + T.ds (p^2) x*rightJostSlope g B p 0)
  have aF : AnalyticOnNhd ℂ F upperHalfStrip := fun k hk =>
    (rightJost_analytic_strip hg B x hk).prod (rightJostSlope_analytic_strip hg B x hk)
  have aH : AnalyticOnNhd ℂ H upperHalfStrip := by
    intro k hk
    have j := rightJost_analytic_strip hg B 0 hk
    have d := rightJostSlope_analytic_strip hg B 0 hk
    have h (Y : ℂ × ℂ) : AnalyticAt ℂ (fun t : ℂ => initialTransfer (scatteringPotential g B) Y (t^2) x) k := (initialTransfer_analytic (V_cont g B) Y (k^2) x).comp (f:=fun t : ℂ => t^2) (analyticAt_id.pow 2)
    have H1 (Y : ℂ × ℂ) := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (h Y)
    have H2 (Y : ℂ × ℂ) := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (h Y)
    exact (((H1 (1,0)).mul j).add ((H1 (0,1)).mul d)).prod
      (((H2 (1,0)).mul j).add ((H2 (0,1)).mul d))
  have eq : F =ᶠ[𝓝 (0:ℂ)] H := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2)] with t ht
    exact jost_repr_disk hg B x (le_of_lt (by simpa using ht : ‖t‖<1/2))
  exact aF.eqOn_of_preconnected_of_eventuallyEq aH (convex_halfSpace_im_gt _).isPreconnected
    (show (0:ℂ)∈upperHalfStrip by norm_num [upperHalfStrip]) eq hp

theorem pairRegular_eq_transfer {g : ℝ} (hg : 0≤g) (B x : ℝ) {p : ℂ}
    (hp : |p.im|<1/2) (hp0 : p≠0) :
    pairRegular g B p x = (jostTransfer g B).s (p^2) x := by
  let T := jostTransfer g B
  let a := rightJost g B p 0
  let b := rightJostSlope g B p 0
  let A := rightJost g B (-p) 0
  let D := rightJostSlope g B (-p) 0
  have h1 : rightJost g B p x = T.c (p^2) x*a+T.s (p^2) x*b :=
    congrArg Prod.fst (jost_repr_strip hg B x (abs_lt.mp hp).1)
  have hm : -(1/2:ℝ)<(-p).im := by rw [Complex.neg_im]; exact neg_lt_neg (abs_lt.mp hp).2
  have h2 : rightJost g B (-p) x = T.c (p^2) x*A+T.s (p^2) x*D := by
    simpa only [neg_sq] using congrArg Prod.fst (jost_repr_strip hg B x hm)
  have hW : A*b-D*a=2*I*p := opposite_jost_W_strip hg hp B 0
  unfold pairRegular
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hp0),h1,h2]
  change A*(_*a+_*b)-a*(_*A+_*D)=_*(2*I*p)
  linear_combination T.s (p^2) x*hW

end ABCFormal.PoschlSeries
