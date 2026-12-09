import ABCFormal.PoschlFourier
import ABCFormal.PoschlODE

/-! Holomorphic momentum dependence of the first spatial derivative. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex
open scoped Topology

private theorem moment_one_analytic {g : ℝ} (hg : 0 ≤ g) {p w : ℂ}
    (hp : ‖p‖ < 1/2) (hw : ‖w‖ < 1) : AnalyticAt ℂ (fun t => moment 1 g t w) p := by
  obtain ⟨K,hK⟩ := major_bounded hg
  have hd : DifferentiableOn ℂ (fun t => moment 1 g t w) pDisk := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      ((summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=‖w‖) (by simpa using hw)).mul_left K)
      (fun n => ((differentiableOn_const _).mul (coeff_diff g n)).mul (differentiableOn_const _)) disk_open
    intro n t ht
    simp only [Pi.mul_apply,norm_mul,norm_pow,Complex.norm_natCast,pow_one]
    have h1 := (coeff_bound hg (le_of_lt ht) n).trans (hK n)
    calc
      _ ≤ (n:ℝ)*K*‖w‖^n := by gcongr
      _ = _ := by ring
  exact hd.analyticAt (disk_open.mem_nhds hp)

theorem rightJostSlope_analytic_at {g : ℝ} (hg : 0 ≤ g) (B x : ℝ) {p : ℂ} (hp : ‖p‖ < 1/2) :
    AnalyticAt ℂ (fun t => rightJostSlope g B t x) p := by
  have hw : ‖(wallArgument B x:ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wallArgument_mem B x).1] using (wallArgument_mem B x).2
  change AnalyticAt ℂ (fun t => Complex.exp (I*t*x) * (I*t*moment 0 g t (wallArgument B x) +
    (2*((wallArgument B x:ℂ)-1))*moment 1 g t (wallArgument B x))) p
  simp only [moment_zero]
  exact ((Complex.differentiable_exp.analyticAt _).comp
    ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)).mul
    (((analyticAt_const.mul analyticAt_id).mul (profile_analytic_at hg hp hw)).add
      (analyticAt_const.mul (moment_one_analytic hg hp hw)))

end ABCFormal.PoschlSeries
