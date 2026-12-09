import TwilightExtensions.RectangleResidue
import Mathlib.Analysis.Calculus.DSlope

/-! # Banach-valued Cauchy evaluation on a finite rectangle -/

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex
open scoped Topology Interval
namespace Twilight

section Banach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem analyticAt_dslope_of_analyticAt {f : ℂ → E} {p w : ℂ}
    (hfp : AnalyticAt ℂ f p) (hfw : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (dslope f p) w := by
  by_cases hwp : w = p
  · subst w
    obtain ⟨P, hP⟩ := hfp
    exact ⟨P.fslope, hP.dslope_fslope⟩
  · have hq : AnalyticAt ℂ (fun z : ℂ => (z - p)⁻¹ • (f z - f p)) w :=
      (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hwp)).smul
        (hfw.sub analyticAt_const))
    apply hq.congr
    filter_upwards [eventually_ne_nhds hwp] with z hzp
    simp only [dslope_of_ne f hzp, slope, vsub_eq_sub]

end Banach
end Twilight
