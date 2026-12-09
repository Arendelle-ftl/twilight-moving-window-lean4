import ABCFormal.PaperPhysicalResolvent
import ABCFormal.PaperAnalyticTransfer
import ABCFormal.MovingBoundaryRoot

/-! Positive-energy limits from the two physical resolvent sheets, with
an arbitrary simultaneous perturbation in real energy and imaginary height. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Complex MeasureTheory Filter Set MovingBoundary
open scoped Topology Interval

private theorem numerator_analytic {Q : ℝ → ℝ} (hQ : Continuous Q) (b : ℝ)
    (k : ℂ) (x y : ℝ) :
    let n := fun l : ℂ => column hQ (l^2) (1,0)
    let s := fun l : ℂ => column hQ (l^2) (0,1)
    let F := fun l => PaperGreenAlgebra.F ((s l).y b) ((s l).slope b) l
    let H := fun l => PaperGreenAlgebra.H ((n l).y b) ((n l).slope b) l
    AnalyticAt ℂ F k ∧ AnalyticAt ℂ (fun l => (s l).y (min x y)*
      (F l*(n l).y (max x y)+H l*(s l).y (max x y))) k := by
  dsimp only
  have sq : AnalyticAt ℂ (fun l : ℂ => l^2) k := analyticAt_id.pow 2
  have Y (u : ℂ × ℂ) (a : ℝ) := (column_entire hQ u (k^2) a).1.comp (f:=fun l : ℂ => l^2) sq
  have D (u : ℂ × ℂ) (a : ℝ) := (column_entire hQ u (k^2) a).2.comp (f:=fun l : ℂ => l^2) sq
  have A : AnalyticAt ℂ (fun l : ℂ => I*l) k := analyticAt_const.mul analyticAt_id
  have F := (D (0,1) b).sub (A.mul (Y (0,1) b))
  have H := (A.mul (Y (1,0) b)).sub (D (1,0) b)
  exact ⟨F,(Y (0,1) _).mul ((F.mul (Y (1,0) _)).add (H.mul (Y (0,1) _)))⟩

theorem kernel_analyticAt {Q : ℝ → ℝ} (hQ : Continuous Q) (b : ℝ) {p : ℂ}
    (hp : (jost hQ p b).y 0 ≠ 0) (x y : ℝ) : AnalyticAt ℂ (fun l => kernel hQ b l x y) p := by
  have hF := ((jost_data hQ p b).2.2 ▸ hp)
  obtain ⟨a,n⟩ := numerator_analytic hQ b p x y
  apply (n.div a hF).congr
  filter_upwards with l
  exact (kernel_eq_ordered hQ b l x y).symm

theorem jost_real_ne_zero {Q : ℝ → ℝ} (hQ : Continuous Q) (b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (jost hQ (t:ℂ) b).y 0 ≠ 0 := by
  rw [(jost_data hQ (t:ℂ) b).2.2, ← Complex.ofReal_pow]
  exact (PaperGreenAlgebra.pair_nonzero (column_det hQ ((t^2:ℝ):ℂ) b)
    (column_reality hQ (t^2) b).1 (column_reality hQ (t^2) b).2 ht).1

/-- The two upper-sheet momenta correspond respectively to the upper and lower
energy resolvents. At every positive energy the jump has the stated normalized
rank-one limit even as both the real part and the height vary. -/
theorem physical_boundary_jump {V : ℝ → ℝ} (loc : LocallyIntegrable V volume) (b : ℝ)
    {E : ℝ} (hE : 0 < E) (x y : ℝ) :
    let hQ := continuous_primitive loc
    let t := Real.sqrt E
    let s := column hQ (E:ℂ) (0,1)
    let F := PaperGreenAlgebra.F (s.y b) (s.slope b)
    Tendsto (fun v : ℝ × ℝ =>
      (kernel hQ b (momentum true v.1 v.2) x y-kernel hQ b (momentum false v.1 v.2) x y)/
        (2*(Real.pi:ℂ)*I)) (𝓝 (E,0))
      (𝓝 ((t:ℂ)*s.y x*s.y y/((Real.pi:ℂ)*F t*F (-(t:ℂ))))) := by
  let hQ := continuous_primitive loc
  let t := Real.sqrt E
  have ht : 0 < t := Real.sqrt_pos.mpr hE
  have he : (t:ℂ)^2 = (E:ℂ) := by rw [← Complex.ofReal_pow,Real.sq_sqrt hE.le]
  have N := jost_real_ne_zero hQ b ht.ne'
  have M : (jost hQ (-(t:ℂ)) b).y 0 ≠ 0 := by
    rw [← Complex.ofReal_neg]; exact jost_real_ne_zero hQ b (neg_ne_zero.mpr ht.ne')
  have lim (sg : Bool) := (momentum_continuous sg).tendsto (E,0)
  have L := lim true
  have R := lim false
  simp only [momentum_at_nonneg _ hE.le, ite_true,Bool.false_eq_true,ite_false] at L R
  have a := (kernel_analyticAt hQ b N x y).continuousAt.tendsto.comp L
  have c := (kernel_analyticAt hQ b M x y).continuousAt.tendsto.comp R
  have k := (a.sub c).div_const (2*(Real.pi:ℂ)*I)
  have eq := physical_kernel_jump loc b ht.ne' x y
  dsimp only at eq ⊢
  rw [he] at eq
  rw [← eq]
  exact k

end ABCFormal.PaperMeasurableTransfer
