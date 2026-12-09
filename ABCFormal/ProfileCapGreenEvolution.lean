import ABCFormal.ProfileCapGreenPhysicalJump
import ABCFormal.ProfileActionCapRay

/-! Fixed-parameter Fourier evolution written directly as the full real-axis
integral of the jump of the normalized physical Green function. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Complex Filter Set MeasureTheory ProfileCap ProfilePoleCap
open scoped Topology Interval

def capGreenEvolution (B : Barrier) (e h : ℝ→ℝ) (q x t : ℝ) : ℂ :=
  ∫ E in Ioi (0:ℝ), Complex.exp (-I*(E:ℂ)*t)*
    ((B.capGreen e h q x (Real.sqrt E:ℂ)-B.capGreen e h q x (-(Real.sqrt E:ℂ)))/(2*(Real.pi:ℂ)*I))

/-- The density in the contour proof equals the actual resolvent jump after
integration on the whole ray, including the cap's exterior source. -/
theorem capGreenEvolution_eq (B : Barrier) {e h : ℝ→ℝ} {q x : ℝ}
    (hx : x∈Ico 0 B.a) (hh : 0<h q)
    (hR : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0)
    (t : ℝ) :
    B.capGreenEvolution e h q x t =
      fullFourier (fun z => rootEnergy z*B.capMultiplier e h q x z) t := by
  have hr : (B.regular q).v (e q) (B.a+B.d) = -(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d) := by
    linear_combination hR
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (μ:=volume) (s:=Ioi (0:ℝ)) (B.cap_green_jump_ae hx hh hr),
    ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with E hE ht
  have H : (Real.sqrt E:ℂ)=rootEnergy (E:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (le_of_lt ht),rootEnergy]; push_cast; rfl
  exact congrArg (fun z : ℂ => Complex.exp (-I*(E:ℂ)*t)*z) ((hE ht.le).trans (by rw [H];rfl))

/-- The nonzero late-time coefficient for the complete Green-jump integral
at a point of the free well, with the actual nodeless cap preparation. -/
theorem capGreenEvolution_threshold (B : Barrier) {vc : ℝ} {k : ℝ→ℝ} (hk : B.CappedGround vc k) :
    let e := fun q => (k q)^2
    let h := fun q => rootH vc q (k q)
    ∀ᶠ q in atTop, ∀ x∈Ioo 0 B.a, fourierLead (B.capMultiplier e h q x 0)≠0 ∧
      Tendsto (fun t : ℝ => t^(3/2:ℝ) • B.capGreenEvolution e h q x t) atTop
        (𝓝 (fourierLead (B.capMultiplier e h q x 0))) := by
  dsimp only
  filter_upwards [B.capped_whole_threshold hk,hk.mode] with q hq hmode
  intro x hx
  obtain ⟨hn,hlim⟩ := hq.1 x hx
  refine ⟨hn,hlim.congr (fun t => ?_)⟩
  rw [B.capGreenEvolution_eq (q:=q) (e:=fun q => (k q)^2) (h:=fun q => rootH vc q (k q))
    (Ioo_subset_Ico_self hx) hmode.2.1 hmode.2.2.2.2.1]

end ABCFormal.ProfileModel.Barrier
