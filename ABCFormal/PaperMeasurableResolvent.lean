import ABCFormal.PaperMeasurableGreen
import ABCFormal.PaperGreenWeak
import ABCFormal.PaperGreenCompact

/-! Physical-sheet Green kernel for a bounded measurable compactly supported
potential. All Cauchy columns are obtained by solving the quasiderivative system. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Complex MeasureTheory Set Filter Twilight MovingGreen
open scoped Topology Interval ENNReal

def kernel {Q : ℝ → ℝ} (hq : Continuous Q) (b : ℝ) (p : ℂ) (x y : ℝ) :=
  let s := column hq (p^2) (0,1)
  let o := jost hq p b
  s.y (min x y) * o.y (max x y) / o.y 0

private theorem zero_tail {f g : ℝ → ℂ} {R x : ℝ} (h : R ≤ x)
    (cut : ∀ t, R ≤ t → f t = 0) : (∫ t in R..x, g t*f t)=0 := by
  calc
    _ = ∫ _t in R..x, (0:ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le h] at ht
      simp [cut t ht.1]
    _ = 0 := by simp

/-- The resolvent graph equation with its spatial kernel, for an arbitrary
compact continuous source, including sources and detectors beyond the exit. -/
theorem measurable_kernel_graph {V : ℝ → ℝ} (loc : LocallyIntegrable V volume)
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    {b : ℝ} (ext : ∀ x, b < x → V x = 0) {p : ℂ} (hp : 0 < p.im)
    (hF : (jost (continuous_primitive loc) p b).y 0 ≠ 0)
    {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    let F := (hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) hc).toLp f
    ∃ u : HalfLineSpace, (u,p^2 • u + F) ∈ (PaperGreen.hamiltonian V hv).graph ∧
      (u : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x =>
        ∫ y in Ioi (0:ℝ), kernel (continuous_primitive loc) b p x y*f y := by
  let Q := primitive V
  let hQ := continuous_primitive loc
  let s := column hQ (p^2) (0,1)
  let o := jost hQ p b
  have hs (x : ℝ) := s.dy x
  have ho (x : ℝ) := o.dy x
  have cs : Continuous s.y := continuous_iff_continuousAt.mpr fun x => (hs x).continuousAt
  have co : Continuous o.y := continuous_iff_continuousAt.mpr fun x => (ho x).continuousAt
  obtain ⟨R₀,hr,hcut⟩ := compactSource_exists_positive_cutoff hc
  let R := max R₀ b
  have hR : 0 ≤ R := hr.le.trans (le_max_left ..)
  have cut (x : ℝ) (hx : R ≤ x) : f x = 0 := hcut x ((le_max_left ..).trans hx)
  let L := left s.y f
  let T := fun x => ∫ t in x..R, o.y t*f t
  have dL (x : ℝ) : HasDerivAt L (s.y x*f x) x :=
    intervalIntegral.integral_hasDerivAt_right ((cs.mul hf).intervalIntegrable _ _)
      (cs.mul hf).aestronglyMeasurable.stronglyMeasurableAtFilter (cs.mul hf).continuousAt
  have dT (x : ℝ) : HasDerivAt T (-(o.y x*f x)) x :=
    intervalIntegral.integral_hasDerivAt_left ((co.mul hf).intervalIntegrable _ _)
      (co.mul hf).aestronglyMeasurable.stronglyMeasurableAtFilter (co.mul hf).continuousAt
  let Y := fun x => (o.y x*L x+s.y x*T x)/o.y 0
  let U := fun x => (o.r x*L x+s.r x*T x)/o.y 0
  have dY (x : ℝ) : HasDerivAt Y ((Q x:ℂ)*Y x+U x) x := by
    apply ((((o.dy x).mul (dL x)).add ((s.dy x).mul (dT x))).div_const _).congr_deriv
    dsimp only [Y,U,Q]
    ring
  have dU (x : ℝ) : HasDerivAt U (-((Q x:ℂ)^2+p^2)*Y x-(Q x:ℂ)*U x-f x) x := by
    have W := jost_wronskian hQ p b x
    change o.y x*((Q x:ℂ)*s.y x+s.r x)-((Q x:ℂ)*o.y x+o.r x)*s.y x=o.y 0 at W
    have wz : o.y x*s.r x-o.r x*s.y x=o.y 0 := by linear_combination W
    apply ((((o.dr x).mul (dL x)).add ((s.dr x).mul (dT x))).div_const _).congr_deriv
    change (_+_)/o.y 0 = -((Q x:ℂ)^2+p^2)*Y x-(Q x:ℂ)*U x-f x
    dsimp only [Y,U]
    field_simp [show o.y 0 ≠ 0 from hF]
    linear_combination -(f x)*wz
  have cy : Continuous Y := continuous_iff_continuousAt.mpr fun x => (dY x).continuousAt
  have left_out {x : ℝ} (hx : R ≤ x) : L x = L R := by
    have ch := cs.fun_mul hf
    have eq := intervalIntegral.integral_add_adjacent_intervals (ch.intervalIntegrable (μ:=volume) 0 R)
      (ch.intervalIntegrable R x)
    simpa only [zero_tail hx cut,add_zero,L,left] using eq.symm
  let A := L R/o.y 0
  have exterior {x : ℝ} (hx : R ≤ x) : Y x = A*incident p b x := by
    have hz : T x = 0 := by dsimp only [T]; rw [intervalIntegral.integral_symm,zero_tail hx cut,neg_zero]
    have he : o.y x = incident p b x := jost_exterior loc ext p ((le_max_right ..).trans hx)
    dsimp only [Y,A]; rw [hz,left_out hx,he]; ring
  have hlp : MemLp Y 2 halfLineMeasure := by
    apply continuous_memLp_two_of_exp_norm_tail cy hR hp (C:=‖A‖*Real.exp (-p.im*(R-b)))
    intro x hx
    rw [exterior hx,norm_mul,incident,norm_exp]
    have he : (I*p*((x-b:ℝ):ℂ)).re = -p.im*(x-b) := by simp [Complex.mul_re]
    rw [he, show -p.im*(x-b)=(-p.im*(x-R))+(-p.im*(R-b)) by ring,Real.exp_add]
    ring
  have hw : Y 0 = 0 := by
    have hw' : s.y 0 = 0 := (column_initial hQ (p^2) (0,1)).1
    simp [Y,L,left,hw']
  have hcQ (x : ℝ) : (Q x:ℂ) = ∫ t in (0:ℝ)..x, (V t:ℂ) := intervalIntegral.integral_ofReal.symm
  refine ⟨hlp.toLp Y, PaperGreen.quasi_forced_graph hv loc hQ hcQ hf hlp
    (hf.memLp_of_hasCompactSupport hc) hw dY dU, ?_⟩
  filter_upwards [hlp.coeFn_toLp, ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with x hu hx
  rw [hu]
  exact (PaperGreen.integrate_ordered s.y o.y cs co (o.y 0) hf hR cut hx.le).symm

end ABCFormal.PaperMeasurableTransfer
