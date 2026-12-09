import ABCFormal.PaperOffsetSpectral
import ABCFormal.MovingBoundaryRoot

/-! Two-sided physical boundary values before spatial integration. The
incoming and outgoing momenta coincide below the translated floor. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Complex Set Filter CapWave Square Twilight MovingBoundary
open scoped Topology

private theorem negative_real_entries {s b L E : ℝ} (hL : 0 < L) (hE : E<0) :
    ∃ u v : ℝ, 0<u ∧ 0<v ∧ U s b L E=u ∧ V s b L E=v := by
  have pos (r x : ℝ) (hx : 0<x) :
      0 < barrierSine (r^2-E) x ∧ 0 < barrierCosine (r^2-E) x := by
    have hr : 0<r^2-E := sub_pos.mpr (hE.trans_le (sq_nonneg _))
    simp only [barrierSine,barrierCosine,ite_eq_right hr.ne',ite_eq_left hr,ite_eq_left hr.le]
    exact ⟨div_pos (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hr) hx))
      (Real.sqrt_pos.mpr hr),Real.cosh_pos _⟩
  let A := barrierSine (s^2-E) 1
  let B := barrierCosine (s^2-E) 1
  let C := barrierCosine (b^2-E) L
  let D := barrierSine (b^2-E) L
  have ⟨hA,hB⟩ := pos s 1 zero_lt_one
  have ⟨hD,hC⟩ := pos b L hL
  have hr := sub_pos.mpr (hE.trans_le (sq_nonneg b))
  refine ⟨C*A+D*B,(b^2-E)*D*A+C*B,add_pos (mul_pos hC hA) (mul_pos hD hB),
    add_pos (mul_pos (mul_pos hr hD) hA) (mul_pos hC hB),?_,?_⟩ <;>
    simp only [U,V,well_real,wellD_real,A,B,C,D,ofReal_add,ofReal_sub,ofReal_mul,ofReal_pow]

theorem physical_wall_boundary {s b L : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (E : ℝ) (upper : Bool) :
    V s b L E - I * momentum upper E 0 * U s b L E ≠ 0 := by
  by_cases hE : 0≤E
  · have hp : (Real.sqrt E:ℂ)^2=(E:ℂ) := by exact_mod_cast Real.sq_sqrt hE
    have hpair := determinant_pair s b L hp
    have hn := (mul_ne_zero_iff.mp (hpair ▸ delta_ne_real hs hb hL hE))
    cases upper <;> simp [momentum_at_nonneg _ hE, hn.1, hn.2]
  · have he := lt_of_not_ge hE
    obtain ⟨u,v,hu,hv,hU,hV⟩ := negative_real_entries (s:=s) (b:=b) hL he
    rw [momentum_at_nonpos _ he.le,hU,hV]
    have hI : I*((Real.sqrt (-E):ℂ)*I) = -(Real.sqrt (-E):ℂ) := by
      calc _ = (Real.sqrt (-E):ℂ)*(I*I) := by ring
           _ = _ := by simp
    rw [hI,neg_mul,sub_neg_eq_add,← ofReal_mul,← ofReal_add]
    exact ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg hv (mul_nonneg (Real.sqrt_nonneg _) hu.le)).ne'

private theorem regular_analytic (s b L : ℝ) (X : CapSite) (z : ℂ) :
    AnalyticAt ℂ (fun w => capRegularWave s b L w X) z ∧
    AnalyticAt ℂ (fun w => capCompanionWave s b L w X) z := by
  have hS (r x : ℝ) := well_analytic r x z
  have hC (r x : ℝ) := wellD_analytic r x z
  have hU (y : ℝ) : AnalyticAt ℂ (U s b y) z := ((hC ..).mul (hS ..)).add ((hS ..).mul (hC ..))
  have hV (y : ℝ) : AnalyticAt ℂ (V s b y) z :=
    (((analyticAt_const.sub analyticAt_id).mul (hS ..)).mul (hS ..)).add ((hC ..).mul (hC ..))
  have hW (y : ℝ) : AnalyticAt ℂ (Uc s b y) z :=
    ((hC ..).mul (hC ..)).add ((hS ..).mul ((analyticAt_const.sub analyticAt_id).mul (hS ..)))
  have hT (y : ℝ) : AnalyticAt ℂ (Vc s b y) z :=
    (((analyticAt_const.sub analyticAt_id).mul (hS ..)).mul (hC ..)).add
      ((hC ..).mul ((analyticAt_const.sub analyticAt_id).mul (hS ..)))
  cases X with
  | well x => exact ⟨hS .., hC ..⟩
  | barrier x => exact ⟨hU x,hW x⟩
  | exterior x =>
    have he := (analyticAt_energyBarrierCosine x (-z)).comp analyticAt_id.neg
    have hf := (analyticAt_energyBarrierSine x (-z)).comp analyticAt_id.neg
    exact ⟨((hU L).mul he).add ((hV L).mul hf),((hW L).mul he).add ((hT L).mul hf)⟩

/-- The matched logarithmic derivative is holomorphic through either real
physical-sheet boundary point, viewed in the local momentum variable. -/
theorem outgoingSlope_analytic {s b L : ℝ} {p : ℂ}
    (hne : V s b L (p^2) - I*p*U s b L (p^2) ≠ 0) :
    AnalyticAt ℂ (fun k : ℂ => outgoingSlope s b L (k^2) k) p := by
  have hu : AnalyticAt ℂ (U s b L) (p^2) := (regular_analytic s b L (.barrier L) (p^2)).1
  have hn : AnalyticAt ℂ (thetaExit s b L) (p^2) := (regular_analytic s b L (.barrier L) (p^2)).2
  have hV : AnalyticAt ℂ (V s b L) (p^2) :=
    (((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)).mul (well_analytic ..)).add
      ((wellD_analytic ..).mul (wellD_analytic ..))
  have hT : AnalyticAt ℂ (thetaSlope s b L) (p^2) :=
    (((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)).mul (wellD_analytic ..)).add
      ((wellD_analytic ..).mul ((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)))
  have hsqA : AnalyticAt ℂ (fun k : ℂ => k^2) p := analyticAt_id.pow 2
  have hIp : AnalyticAt ℂ (fun k : ℂ => I*k) p := analyticAt_const.mul analyticAt_id
  exact ((hIp.mul (hn.comp (f:=fun k : ℂ => k^2) hsqA)).sub (hT.comp (f:=fun k : ℂ => k^2) hsqA)).div
      ((hV.comp (f:=fun k : ℂ => k^2) hsqA).sub (hIp.mul (hu.comp (f:=fun k : ℂ => k^2) hsqA))) hne

end ABCFormal.PaperOffset
