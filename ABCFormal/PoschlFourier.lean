import ABCFormal.FourierEndpoint
import ABCFormal.PoschlCut
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The complex momentum multiplier of the exact hypergeometric expression is
holomorphic near zero. Composing with the principal momentum square root gives
the edge regularity needed for an actual real-energy window Fourier integral. -/
noncomputable section
namespace ABCFormal
open Filter Set Complex
open scoped Topology

/-- A regular multiplier may be analytic in momentum rather than in energy. -/
theorem fourier_analytic_momentum_endpoint {D : ℂ → ℂ} (hD : AnalyticAt ℂ D 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℝ, 0 < L → L ≤ ε →
    Tendsto (fun t : ℝ => t ^ (3/2 : ℝ) • windowFourier (D ∘ rootEnergy) L t)
      atTop (𝓝 (fourierLead (D 0))) := by
  have hroot : Tendsto rootEnergy (𝓝 0) (𝓝 0) := by
    have hh : ContinuousAt rootEnergy 0 :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
    simpa [rootEnergy] using hh.tendsto
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hroot.eventually hD.eventually_analyticAt)
  refine ⟨r/4,by positivity,?_⟩
  intro L hL hLr
  have han {z : ℂ} (hz : z ∈ Icc (0:ℝ) L ×ℂ Icc (-L) 0) :
      AnalyticAt ℂ D (rootEnergy z) := by
    apply h
    rw [Metric.mem_ball,dist_zero_right]
    have hh := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz.1.1, abs_of_nonpos hz.2.2] at hh
    linarith [hz.1.2,hz.2.1]
  let A := D ∘ rootEnergy
  have hn : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hc : ContinuousOn (fun z => A z /(L:ℂ)) (Icc (0:ℝ) L ×ℂ Icc (-L) 0) := by
    intro z hz
    have hh : ContinuousAt rootEnergy z :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz.1.1) (by norm_num)
    exact (((han hz).continuousAt.comp hh).div continuousAt_const hn).continuousWithinAt
  have hd : DifferentiableOn ℂ (fun z => A z /(L:ℂ)) (Ioo (0:ℝ) L ×ℂ Ioo (-L) 0) := by
    intro z hz
    have hh : DifferentiableAt ℂ rootEnergy z :=
      differentiableAt_id.cpow_const (c:=(1/2:ℂ)) (Or.inl hz.1.1)
    have hz' : z ∈ Icc (0:ℝ) L ×ℂ Icc (-L) 0 :=
      ⟨⟨hz.1.1.le,hz.1.2.le⟩, hz.2.1.le,hz.2.2.le⟩
    exact (((han hz').differentiableAt.comp z hh).div_const (L:ℂ)).differentiableWithinAt
  have hh := fourier_sqrt_endpoint hL hL hc hd
  have hcoef : (L:ℂ)*rootEnergy (-I)*(A 0/(L:ℂ)) = rootEnergy (-I)*D 0 := by
    have h0 : A 0 = D 0 := by simp [A,rootEnergy]
    rw [h0]; field_simp
  rw [hcoef] at hh
  apply hh.congr
  intro t
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [A]
  field_simp [hn]

namespace PoschlSeries

def pDisk := {p : ℂ | ‖p‖ < 1/2}
theorem disk_open : IsOpen pDisk := isOpen_lt continuous_norm continuous_const
private theorem disk_zero : (0:ℂ) ∈ pDisk := by norm_num [pDisk]

theorem coeff_diff (g : ℝ) (n : ℕ) : DifferentiableOn ℂ (fun p => coeff g p n) pDisk := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    exact (ih.mul (differentiableOn_const _)).div
      ((differentiableOn_const _).mul ((differentiableOn_const _).sub
        ((differentiableOn_const _).mul differentiableOn_id)))
      (fun p hp => mul_ne_zero (by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0))
        (den_ne (le_of_lt hp) n))

theorem profile_analytic_at {g : ℝ} (hg : 0 ≤ g) {p w : ℂ} (hp : ‖p‖ < 1/2) (hw : ‖w‖ < 1) :
    AnalyticAt ℂ (fun q => profile g q w) p := by
  obtain ⟨M,hM⟩ := major_bounded hg
  have hd : DifferentiableOn ℂ (fun p => profile g p w) pDisk := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left M)
      (fun n => (coeff_diff g n).mul (differentiableOn_const _)) disk_open
    intro n p hp
    rw [Pi.mul_apply, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((coeff_bound hg (le_of_lt hp) n).trans (hM n)) (by positivity)
  exact hd.analyticAt (disk_open.mem_nhds hp)

theorem profile_analytic_momentum {g : ℝ} (hg : 0 ≤ g) {w : ℂ} (hw : ‖w‖ < 1) :
    AnalyticAt ℂ (fun p => profile g p w) 0 := profile_analytic_at hg (by norm_num) hw

theorem rightJost_analytic_at {g : ℝ} (hg : 0 ≤ g) (B x : ℝ) {p : ℂ} (hp : ‖p‖ < 1/2) :
    AnalyticAt ℂ (fun q => rightJost g B q x) p := by
  apply AnalyticAt.mul
  · exact (Complex.differentiable_exp.analyticAt _).comp
      ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)
  · apply profile_analytic_at hg hp
    simpa [Complex.norm_real,Real.norm_eq_abs, abs_of_pos (wallArgument_mem B x).1] using
      (wallArgument_mem B x).2

theorem rightJost_analytic_momentum {g : ℝ} (hg : 0 ≤ g) (B x : ℝ) :
    AnalyticAt ℂ (fun p => rightJost g B p x) 0 := rightJost_analytic_at hg B x (by norm_num)

private theorem crest_analytic {g : ℝ} (hg : 0 ≤ g) :
    AnalyticAt ℂ (crestDerivativeSeries g) 0 := by
  obtain ⟨M,hM⟩ := major_bounded hg
  have hd : DifferentiableOn ℂ (crestDerivativeSeries g) pDisk := by
    apply Complex.differentiableOn_tsum_of_summable_norm (crest_major_summable M)
      (fun n => ((coeff_diff g (n+1)).mul (differentiableOn_const _)).mul (differentiableOn_const _))
      disk_open
    exact fun n p hp => crest_term_bound hg (le_of_lt hp) hM n
  exact hd.analyticAt (disk_open.mem_nhds disk_zero)

theorem wronskian_analytic_momentum {g : ℝ} (hg : 0 < g) (B : ℝ) :
    AnalyticAt ℂ (wronskian g B) 0 := by
  have he : AnalyticAt ℂ (fun p : ℂ => Complex.exp (I*p*B)) 0 :=
    (Complex.differentiable_exp.analyticAt _).comp
      ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)
  exact
    (((analyticAt_const.mul (rightJost_analytic_momentum hg.le B B)).mul he).mul
      (((analyticAt_const.mul analyticAt_id).mul (profile_analytic_momentum hg.le (by norm_num :
        ‖(1/2:ℂ)‖<1))).sub ((crest_analytic hg.le).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0))))

theorem densityFactor_analytic_momentum {g : ℝ} (hg : 0 < g) (B x y : ℝ) :
    AnalyticAt ℂ (densityFactor g B x y) 0 := by
  have hW := wronskian_analytic_momentum hg B
  have hN (x : ℝ) : AnalyticAt ℂ (fun p => dirichletNumerator g B p x) 0 :=
    ((rightJost_analytic_momentum hg.le B 0).mul (rightJost_analytic_momentum hg.le B (2*B-x))).sub
      ((rightJost_analytic_momentum hg.le B (2*B)).mul (rightJost_analytic_momentum hg.le B x))
  have hJ := rightJost_analytic_momentum hg.le B 0
  have hJ' : AnalyticAt ℂ (fun p : ℂ => rightJost g B p 0) (-(0:ℂ)) := by simpa using hJ
  exact (((hN x).div hW (wronskian_zero_ne hg B)).mul ((hN y).div hW (wronskian_zero_ne hg B))).div
    (hJ.mul (hJ'.comp analyticAt_id.neg)) (by simp [rightJost_zero_ne hg.le])

/-- Real-energy localized Fourier asymptotic of the explicit C density. -/
theorem kernel_window_endpoint {g x y : ℝ} (hg : 0 < g) (B : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let D := fun p => densityFactor g B x y p / (Real.pi:ℂ)
    fourierLead (D 0) ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℝ, 0 < L → L ≤ ε →
      Tendsto (fun t : ℝ => t^(3/2:ℝ) • windowFourier (D ∘ rootEnergy) L t)
        atTop (𝓝 (fourierLead (D 0))) :=
  ⟨(fourierLead_ne_zero_iff _).mpr (div_ne_zero (densityFactor_zero_ne hg B hx hy)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
   fourier_analytic_momentum_endpoint ((densityFactor_analytic_momentum hg B x y).div analyticAt_const (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))⟩

end PoschlSeries
end ABCFormal
