import ABCFormal.CapSpectrumProjection
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The capped preparation for an arbitrary finite barrier. The coefficient
in the overlap at the resonance is a moving divided difference: the resonance
and cap energies can approach one another at any rate. -/
noncomputable section
namespace ABCFormal.ProfileCap
open Set Filter Complex MeasureTheory Metric
open scoped Topology Interval
set_option maxHeartbeats 1200000

/-- A complex divided difference at two moving points for a locally
uniformly convergent holomorphic family. No separation bound between the
points is required. -/
theorem moving_divided_difference {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ} {x y : ι → ℂ}
    (hU : IsOpen U) (h₀ : z₀ ∈ U)
    (hF : TendstoLocallyUniformlyOn F f l U)
    (hhol : ∀ᶠ q in l, DifferentiableOn ℂ (F q) U)
    (hx : Tendsto x l (𝓝 z₀)) (hy : Tendsto y l (𝓝 z₀)) (hne : ∀ᶠ q in l, y q ≠ x q) :
    Tendsto (fun q => (F q (y q)-F q (x q))/(y q-x q)) l (𝓝 (deriv f z₀)) := by
  let c := deriv f z₀
  have hc : ContinuousAt (deriv f) z₀ :=
    ((hF.differentiableOn hhol hU).analyticAt (hU.mem_nhds h₀)).deriv.continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have e : 0 < ε/3 := by positivity
  have hV : U ∩ (deriv f) ⁻¹' ball c (ε/3) ∈ 𝓝 z₀ :=
    inter_mem (hU.mem_nhds h₀) (hc.tendsto (ball_mem_nhds _ e))
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  let B := closedBall z₀ r
  have hBU : B ⊆ U := fun z hz => (hsub hz).1
  have hd := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp (hF.deriv hhol hU) B hBU
    (isCompact_closedBall _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hd (ε/3) e,
    hx (closedBall_mem_nhds _ hr),hy (closedBall_mem_nhds _ hr),hne,hhol] with q hq hxb hyb hne hdif
  have bd (z : ℂ) (hz : z ∈ B) : ‖deriv (F q) z - c‖ ≤ ε/3 + ε/3 := by
    calc
      _ ≤ ‖deriv (F q) z-deriv f z‖ + ‖deriv f z-c‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ _ := by
        apply add_le_add
        · rw [←dist_eq_norm, dist_comm]
          exact (hq z hz).le
        · have hm : deriv f z ∈ ball c (ε/3) := (hsub hz).2
          simpa only [dist_eq_norm] using (Metric.mem_ball.mp hm).le
  have diff (z : ℂ) (hz : z∈B) :
      HasDerivWithinAt (fun w => F q w - c*w) (deriv (F q) z-c) B z := by
    simpa using! (((hdif.differentiableAt (hU.mem_nhds (hBU hz))).hasDerivAt).fun_sub
      ((hasDerivAt_id z).const_mul c)).hasDerivWithinAt (s:=B)
  have H := (convex_closedBall z₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le diff bd hxb hyb
  have hn : y q - x q ≠ 0 := sub_ne_zero.mpr hne
  rw [dist_eq_norm,show (F q (y q)-F q (x q))/(y q-x q)-deriv f z₀ =
    ((F q (y q)-c*y q)-(F q (x q)-c*x q))/(y q-x q) by dsimp [c]; field_simp; ring,
    norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr H |>.trans_lt (by linarith)

/-- Real-space Cauchy data for the open and capped modes, on the common
part of their potentials. Only one-sided equations are needed at interfaces. -/
structure CommonModes (b : ℝ) (V : ℝ → ℂ) (z ev : ℂ) (u du ψ dψ : ℝ → ℂ) : Prop where
  regular : ContinuousOn u (Icc 0 b)
  regularSlope : ContinuousOn du (Icc 0 b)
  capped : ContinuousOn ψ (Icc 0 b)
  cappedSlope : ContinuousOn dψ (Icc 0 b)
  regularODE : ∀ x ∈ Ioo 0 b, HasDerivWithinAt u (du x) (Ioi x) x ∧
    HasDerivWithinAt du ((V x-z)*u x) (Ioi x) x
  cappedODE : ∀ x ∈ Ioo 0 b, HasDerivWithinAt ψ (dψ x) (Ioi x) x ∧
    HasDerivWithinAt dψ ((V x-ev)*ψ x) (Ioi x) x
  wall : u 0 = 0 ∧ ψ 0 = 0

/-- Lagrange's identity for any profile, with a square-integrable Robin
tail attached at b. -/
theorem finite_pairing {b : ℝ} {V : ℝ → ℂ} {z ev h : ℂ} {u du ψ dψ : ℝ → ℂ}
    (hb : 0 ≤ b) (H : CommonModes b V z ev u du ψ dψ) (hR : dψ b = -h*ψ b) :
    (ev-z)*(∫ x in (0)..b, u x*ψ x) = ψ b*(h*u b+du b) := by
  have hd (x : ℝ) (hx : x∈Ioo 0 b) : HasDerivWithinAt (fun t => du t*ψ t-u t*dψ t)
      ((ev-z)*(u x*ψ x)) (Ioi x) x := by
    obtain ⟨hu,hdu⟩ := H.regularODE x hx
    obtain ⟨hg,hdg⟩ := H.cappedODE x hx
    exact ((hdu.mul hg).sub (hu.mul hdg)).congr_deriv (by ring)
  have W := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb
    ((H.regularSlope.mul H.capped).sub (H.regular.mul H.cappedSlope)) hd
    ((continuousOn_const.mul (H.regular.mul H.capped)).intervalIntegrable_of_Icc hb)
  simp only [Pi.sub_apply,Pi.mul_apply] at W
  rw [intervalIntegral.integral_const_mul,H.wall.1,H.wall.2,hR] at W
  linear_combination W

/-- Interior integral and explicitly integrated exponential exterior of the
full cap preparation. -/
def overlap (b : ℝ) (z h : ℂ) (u du ψ : ℝ → ℂ) : ℂ :=
  (∫ x in (0)..b, u x*ψ x) + ψ b*(h*u b+du b)/(h^2+z)

theorem full_pairing {b : ℝ} {V : ℝ → ℂ} {z ev h : ℂ} {u du ψ dψ : ℝ → ℂ}
    (hb : 0 ≤ b) (H : CommonModes b V z ev u du ψ dψ) (hR : dψ b = -h*ψ b)
    (hn : h^2+z ≠ 0) :
    (ev-z)*(h^2+z)*overlap b z h u du ψ = (h^2+ev)*ψ b*(h*u b+du b) := by
  have hfinite := finite_pairing hb H hR
  let A := ψ b*(h*u b+du b)
  have hclear : (h^2+z)*(A/(h^2+z)) = A := by field_simp
  change (ev-z)*(h^2+z)*((∫ x in (0)..b, u x*ψ x)+A/(h^2+z))=_
  rw [mul_assoc, mul_add, hclear]
  dsimp [A]
  linear_combination (h^2+z)*hfinite

end ABCFormal.ProfileCap
