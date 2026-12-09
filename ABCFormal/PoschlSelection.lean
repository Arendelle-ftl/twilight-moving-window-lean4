import ABCFormal.PoschlCrestPhase
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Local simple-zero selection by a quantitative contraction, and its
application to the normalized outgoing wall determinant. -/
noncomputable section
open Set Filter Metric Complex
open scoped Topology NNReal
namespace ABCFormal.PoschlSeries

/-- A derivative estimate and a small residual produce an actual simple zero
and uniqueness in the whole comparison disk. -/
theorem simple_zero_disk {F : ℂ → ℂ} {a c : ℂ} {r : ℝ} (hc : c≠0) (hr : 0<r)
    (hA : ∀ z ∈ closedBall a r, DifferentiableAt ℂ F z ∧ ‖1-deriv F z/c‖ ≤ 1/2)
    (hF : ‖F a / c‖ ≤ r/2) :
    ∃ z ∈ closedBall a r, F z=0 ∧ deriv F z≠0 ∧ dist z a ≤ 2*‖F a/c‖ ∧
      ∀ w ∈ closedBall a r, F w=0 → w=z := by
  let T := fun z => z-F z/c
  let S := closedBall a r
  have hac : a∈S := mem_closedBall_self hr.le
  have dl (z : ℂ) (hz : z∈S) : HasDerivAt T (1-deriv F z/c) z :=
    (hasDerivAt_id z).sub ((hA z hz).1.hasDerivAt.div_const c)
  have hL (x : ℂ) (hx : x∈S) (y : ℂ) (hy : y∈S) : dist (T x) (T y) ≤ (1/2)*dist x y := by
    simpa only [dist_eq_norm] using (convex_closedBall a r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (dl z hz).hasDerivWithinAt) (fun z hz => (hA z hz).2) hy hx
  have hTa : dist (T a) a=‖F a/c‖ := by simp [T]
  have hmap : MapsTo T S S := by
    intro x hx
    have h1 := dist_triangle (T x) (T a) a
    have h2 := hL x hx a hac
    change dist x a≤r at hx
    change dist (T x) a≤r
    linarith [hTa]
  have hcontract : ContractingWith (1/2:ℝ≥0) (hmap.restrict T S S) := by
    refine ⟨by exact_mod_cast (by norm_num : (1/2:ℝ)<1),LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact_mod_cast hL x x.2 y y.2
  obtain ⟨z,hz,hfix,-,-⟩ := hcontract.exists_fixedPoint' isClosed_closedBall.isComplete
    hmap hac (edist_ne_top _ _)
  have heq : T z=z := hfix
  have hz0 : F z=0 := by
    have hdiv : F z/c=0 := by simpa [T] using heq
    exact (div_eq_zero_iff.mp hdiv).resolve_right hc
  have hzD : deriv F z≠0 := by
    rintro h
    have HH := (hA z hz).2
    norm_num [h] at HH
  refine ⟨z,hz,hz0,hzD,?_,?_⟩
  · have h1 := dist_triangle (T z) (T a) a
    have h2 := hL z hz a hac
    rw [heq] at h1 h2
    linarith [hTa]
  · intro w hw hw0
    have H := hL w hw z hz
    rw [heq,show T w=w by simp [T,hw0]] at H
    exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

/-- The family version yields a selected convergent branch. Inputs concern
the determinant and its derivative, not the existence of a zero. -/
theorem select_simple_branch {F : ℝ → ℂ → ℂ} {a c : ℂ} {r : ℝ}
    (hc : c≠0) (hr : 0<r) (hF : Tendsto (fun q => F q a) atTop (𝓝 0))
    (hD : ∀ᶠ q in atTop, ∀ z ∈ closedBall a r,
      DifferentiableAt ℂ (F q) z ∧ ‖1-deriv (F q) z/c‖ ≤ 1/2) :
    ∃ p : ℝ → ℂ, Tendsto p atTop (𝓝 a) ∧ ∀ᶠ q in atTop,
      p q ∈ closedBall a r ∧ F q (p q)=0 ∧ deriv (F q) (p q)≠0 ∧
      ∀ w ∈ closedBall a r, F q w=0 → w=p q := by
  classical
  let OK := fun (q:ℝ) (z:ℂ) => z∈closedBall a r ∧ F q z=0 ∧ deriv (F q) z≠0 ∧
    dist z a ≤ 2*‖F q a/c‖ ∧ ∀ w∈closedBall a r, F q w=0 → w=z
  have hh : Tendsto (fun q => ‖F q a/c‖) atTop (𝓝 0) := by simpa using (hF.div_const c).norm
  have hgood : ∀ᶠ q in atTop, ∃ z, OK q z := by
    filter_upwards [hD,hh.eventually (ge_mem_nhds (half_pos hr))] with q hd hf
    exact simple_zero_disk hc hr hd hf
  let p := fun q => if H : ∃ z, OK q z then H.choose else a
  have hP : ∀ᶠ q in atTop, OK q (p q) := by
    filter_upwards [hgood] with q h
    simpa only [p,dite_eq_left h] using h.choose_spec
  refine ⟨p,?_,hP.mono (fun q h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩)⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
    (hP.mono (fun q h => h.2.2.2.1))
  simpa using hh.const_mul 2

/-- A locally uniform limit with a simple zero supplies an actual branch of
simple zeros. The finite-parameter functions need only be holomorphic eventually. -/
theorem select_simple_of_locally_uniform {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ}
    (hU : IsOpen U) (ha : a∈U) (hlim : TendstoLocallyUniformlyOn F f atTop U)
    (holo : ∀ᶠ q in atTop, DifferentiableOn ℂ (F q) U) (h0 : f a=0) (h1 : deriv f a≠0) :
    ∃ r : ℝ, 0<r ∧ closedBall a r ⊆ U ∧ ∃ p : ℝ→ℂ, Tendsto p atTop (𝓝 a) ∧
      ∀ᶠ q in atTop, p q∈closedBall a r ∧ F q (p q)=0 ∧ deriv (F q) (p q)≠0 ∧
        ∀ w∈closedBall a r, F q w=0 → w=p q := by
  let c := deriv f a
  have hc : 0<‖c‖ := norm_pos_iff.mpr h1
  have hf := (hlim.differentiableOn holo hU).analyticAt (hU.mem_nhds ha)
  have hclose : ∀ᶠ z in 𝓝 a, dist (deriv f z) c < ‖c‖/4 :=
    hf.deriv.continuousAt.tendsto.eventually (ball_mem_nhds c (by positivity))
  have hmem : {z : ℂ | z∈U ∧ dist (deriv f z) c < ‖c‖/4} ∈ 𝓝 a :=
    inter_mem (hU.mem_nhds ha) hclose
  obtain ⟨r,hr,hin⟩ := nhds_basis_closedBall.mem_iff.mp hmem
  let S := closedBall a r
  have hsub : S ⊆ U := fun z hz => (hin hz).1
  obtain ⟨p,hp,hq⟩ := select_simple_branch h1 hr (by simpa only [h0] using hlim.tendsto_at ha) (by
    have huu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp (hlim.deriv holo hU) S hsub
      (isCompact_closedBall a r)
    filter_upwards [holo,(Metric.tendstoUniformlyOn_iff.mp huu) (‖c‖/4) (by positivity)] with q hq hε
    intro z hz
    refine ⟨hq.differentiableAt (hU.mem_nhds (hsub hz)),?_⟩
    have hsmall : ‖c-deriv (F q) z‖ ≤ ‖c‖/2 := by
      have hdist := dist_triangle c (deriv f z) (deriv (F q) z)
      have e := hε z hz
      have e₀ := (hin hz).2
      rw [dist_comm] at e₀
      change dist (deriv f z) (deriv (F q) z) < _ at e
      rw [← dist_eq_norm]
      linarith
    change ‖1-deriv (F q) z/c‖ ≤ 1/2
    have hcz : c≠0 := h1
    rw [show 1-deriv (F q) z/c=(c-deriv (F q) z)/c by field_simp [hcz],norm_div,
      div_le_iff₀ hc]
    linarith)
  exact ⟨r,hr,hsub,p,hp,hq⟩

def reducedWall (g B : ℝ) (p : ℂ) := crestRatio g B p*reflectedFactor g B p -reflectedFactor g B (-p)

/-- With geometric scaling B(q)=log(2q/μ), the two reflected factors have
already been proved to converge. Thus only the indicated crest scalar remains
in the pointwise convergence of the reduced determinant. -/
theorem reducedWall_limit {μ : ℝ} (hμ : 0<μ) {P : ℝ → ℂ} {p r : ℂ}
    (hP : Tendsto P atTop (𝓝 p)) (hp : |p.im| < 1/2)
    (hR : Tendsto (fun q:ℝ => crestRatio (q^2) (Real.log (2*q/μ)) (P q)) atTop (𝓝 r)) :
    Tendsto (fun q:ℝ => reducedWall (q^2) (Real.log (2*q/μ)) (P q)) atTop
      (𝓝 (r*ABCFormal.PoschlConfluence.besselFactor (μ^2/4) p-
             ABCFormal.PoschlConfluence.besselFactor (μ^2/4) (-p))) := by
  have hp' : -(1/2:ℝ)<(-p).im := by rw [Complex.neg_im]; linarith [(abs_lt.mp hp).2]
  exact (hR.mul (ABCFormal.PoschlConfluence.reflected_wall_bessel_limit hμ (abs_lt.mp hp).1 hP)).sub
    (ABCFormal.PoschlConfluence.reflected_wall_bessel_limit hμ hp' hP.neg)

end ABCFormal.PoschlSeries
