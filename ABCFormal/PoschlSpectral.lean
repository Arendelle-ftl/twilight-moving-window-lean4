import ABCFormal.PoschlPrepared
import ABCFormal.PoschlHighProjection
import ABCFormal.PoschlGreen

/-! Spectral density from the pair of opposite outgoing Jost solutions.
This representation avoids the spurious singularities of a basis constructed
by reflection about the crest. It agrees with the matched Dirichlet kernel at
the threshold, including the normalization of the spatial projections. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex MeasureTheory
open scoped Topology Interval NNReal

def waveProjection (g B L : ℝ) (u : ℝ → ℝ) (p : ℂ) : ℂ :=
  ∫ x : ℝ in (0:ℝ)..L, rightJost g B p x*(u x:ℂ)

theorem waveProjection_analytic {g L : ℝ} (hg : 0 ≤ g) (B : ℝ) (hL : 0 ≤ L)
    {u : ℝ → ℝ} (hu : Continuous u) {p : ℂ} (hp : -(1/2:ℝ) < p.im) :
    AnalyticAt ℂ (waveProjection g B L u) p := by
  let r : ℝ≥0 := ⟨(p.im+1/2)/4, by linarith⟩
  have hr : 0 < r := by change 0 < (p.im+1/2)/4; linarith
  have hdom (w : ℂ) (hw : ‖w‖ < 2*(r:ℝ)) : p+w ∈ upperHalfStrip := by
    change -(1/2:ℝ) < (p+w).im
    rw [Complex.add_im]
    change ‖w‖ < 2*((p.im+1/2)/4) at hw
    linarith [(abs_le.mp (Complex.abs_im_le_norm w)).1]
  let P := fun w : {z : ℂ // ‖z‖ < 2*(r:ℝ)} => (⟨p+w,hdom w w.2⟩ : upperHalfStrip)
  have hP : Continuous P := (continuous_const.add continuous_subtype_val).subtype_mk _
  have ha : AnalyticAt ℂ (fun w => waveProjection g B L u (p+w)) 0 := by
    apply analytic_parameter_integral (f:=fun w x => rightJost g B (p+w) x*(u x:ℂ)) hr hL
    · exact ((jost_joint_strip hg B).comp ((hP.comp continuous_fst).prodMk continuous_snd)).mul
        (Complex.continuous_ofReal.comp (hu.comp continuous_snd))
    · intro x w hw
      exact (((rightJost_analytic_strip hg B x (p := p+w) (hdom w hw)).comp
        (analyticAt_const.add analyticAt_id)).mul analyticAt_const).differentiableAt
  have ha' : AnalyticAt ℂ (fun w => waveProjection g B L u (p+w)) (p-p) := by simpa using ha
  have ht := ha'.comp (f:=fun w : ℂ => w-p) (analyticAt_id.sub analyticAt_const)
  simpa [Function.comp_def] using ht

end ABCFormal.PoschlSeries
