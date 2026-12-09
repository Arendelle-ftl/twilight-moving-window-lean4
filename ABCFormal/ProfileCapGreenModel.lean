import ABCFormal.ProfileCapGreen
import ABCFormal.ProfileCapSource
import ABCFormal.ProfileActionEndpoint

/-! The measured norm entering the crossover is the L² norm of the Green
residue for the normalized, full capped preparation on the actual barrier. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Complex Set Filter MeasureTheory ProfileTransfer ProfileBasis ProfileBox ProfileWall ProfileEndpoint
open scoped Topology Interval

private theorem finite_wall {U : ℝ → ℝ} (h : FiniteProfile U) (a q : ℝ) :
    FiniteProfile (potential U a q) := by
  induction h with
  | smooth hc =>
    exact FiniteProfile.glue a (.smooth continuous_const)
      (continuous_const.mul (hc.comp (continuous_id.sub continuous_const)))
  | @glue U V d hUV hV ih =>
    have hc : Continuous (fun x : ℝ => q^2*V (x-a)) :=
      continuous_const.mul (hV.comp (continuous_id.sub continuous_const))
    by_cases hd : d≤0
    · have e : potential (fun x => if d≤x then V x else U x) a q =
          fun x => if a≤x then q^2*V (x-a) else 0 := by
        funext x; by_cases hx : a≤x
        · simp [potential,hx,le_trans hd (sub_nonneg.mpr hx)]
        · simp [potential,hx]
      rw [e]; exact .glue a (.smooth continuous_const) hc
    · have e : potential (fun x => if d≤x then V x else U x) a q =
          fun x => if a+d≤x then q^2*V (x-a) else potential U a q x := by
        funext x; by_cases hx : a+d≤x
        · have H : a≤x := by linarith
          have H' : d≤x-a := by linarith
          simp [potential,hx,H,H']
        · have H' : ¬d≤x-a := by linarith
          simp [potential,hx,H']
      rw [e]; exact .glue _ ih hc

def greenBasis (B : Barrier) (q : ℝ) : Column (potential B.U B.a q) :=
  Classical.choose ((finite_wall B.finite B.a q).column 0 (fun _ => 1) (fun _ => 0)
    (fun _ => analyticAt_const) (fun _ => analyticAt_const))

theorem greenBasis_initial (B : Barrier) (q : ℝ) (z : ℂ) :
    (greenBasis B q).y z 0=1 ∧ (greenBasis B q).v z 0=0 :=
  Classical.choose_spec ((finite_wall B.finite B.a q).column 0 (fun _ => 1) (fun _ => 0)
    (fun _ => analyticAt_const) (fun _ => analyticAt_const)) z

/-- The actual normalized cap source against the matched resolvent observed
at an arbitrary point of the free well. -/
def capGreen (B : Barrier) (e h : ℝ → ℝ) (q x : ℝ) (p : ℂ) : ℂ :=
  ProfileCapGreen.projected (greenBasis B q) (B.regular q) (B.a+B.d) x (e q) (h q) p /
    (Real.sqrt (B.capMass e h q):ℂ)

theorem full_wall (B : Barrier) (q : ℝ) (p : ℂ) :
    ProfileCapGreen.wall (B.regular q) (B.a+B.d) p =
      jost (neumann B.finite q) (dirichlet B.finite q) B.a B.d p := by
  obtain ⟨hy,hv⟩ := regular_exit B.finite B.a B.width_pos.le q (p^2)
  simp only [ProfileCapGreen.wall,regular,hy,hv,jost,exitD,exitY]

end ABCFormal.ProfileModel.Barrier
