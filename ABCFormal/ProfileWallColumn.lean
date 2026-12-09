import ABCFormal.ProfileTransferGrowth
import ABCFormal.ProfileBasis
import ABCFormal.CapSpectrumIdentity

/-! The canonical wall-regular solution in the free well and an arbitrary
finite-profile barrier. It is entire in energy including at threshold, and
both Cauchy components match at the well--barrier interface. -/
noncomputable section
namespace ABCFormal.ProfileWall
open Set Complex ProfileTransfer ProfileBasis Square Twilight
open scoped Topology

def potential (U : ℝ→ℝ) (a q x : ℝ) : ℝ := if a≤x then q^2*U (x-a) else 0

def free : Column (fun _ => 0) where
  y z x := well 0 x z
  v z x := wellD 0 x z
  cy z := continuous_iff_continuousAt.mpr fun x => ((CapWave.rectangular_regular_ode 0 0 z x).1.1).continuousAt
  cv z := continuous_iff_continuousAt.mpr fun x => ((CapWave.rectangular_regular_ode 0 0 z x).1.2).continuousAt
  dy z x := (CapWave.rectangular_regular_ode 0 0 z x).1.1.hasDerivWithinAt
  dv z x := by simpa only [ofReal_zero,zero_pow (by decide : (2:ℕ)≠0)] using
                  (CapWave.rectangular_regular_ode 0 0 z x).1.2.hasDerivWithinAt (s:=Ici x)
  ay x z := well_analytic 0 x z
  av x z := wellD_analytic 0 x z

/-- Translating the coordinate preserves a right derivative. -/
theorem shiftd {f : ℝ→ℂ} {x a : ℝ} {k : ℂ}
    (hf : HasDerivWithinAt f k (Ici (x-a)) (x-a)) :
    HasDerivWithinAt (fun t => f (t-a)) k (Ici x) x := by
  have hd : HasDerivWithinAt (fun t : ℝ => t-a) 1 (Ici x) x :=
    (hasDerivWithinAt_id x (Ici x)).sub_const a
  have hm : MapsTo (fun t : ℝ => t-a) (Ici x) (Ici (x-a)) := fun t ht => sub_le_sub_right ht a
  simpa only [Function.comp_def, one_smul] using! hf.scomp (h := fun t : ℝ => t-a) x hd hm

private def barrier {U : ℝ→ℝ} (h : FiniteProfile U) (a q : ℝ) :
    Column (fun x => q^2*U (x-a)) where
  y z x := (neumann h q).y z (x-a)*well 0 a z + (dirichlet h q).y z (x-a)*wellD 0 a z
  v z x := (neumann h q).v z (x-a)*well 0 a z + (dirichlet h q).v z (x-a)*wellD 0 a z
  cy z := ((((neumann h q).cy z).comp (continuous_id.sub continuous_const)).mul continuous_const).add
    ((((dirichlet h q).cy z).comp (continuous_id.sub continuous_const)).mul continuous_const)
  cv z := ((((neumann h q).cv z).comp (continuous_id.sub continuous_const)).mul continuous_const).add
    ((((dirichlet h q).cv z).comp (continuous_id.sub continuous_const)).mul continuous_const)
  dy z x := ((shiftd ((neumann h q).dy z (x-a))).mul_const _).add
    ((shiftd ((dirichlet h q).dy z (x-a))).mul_const _)
  dv z x := (((shiftd ((neumann h q).dv z (x-a))).mul_const _).add
    ((shiftd ((dirichlet h q).dv z (x-a))).mul_const _)).congr_deriv (by ring)
  ay x z := (((neumann h q).ay (x-a) z).mul (well_analytic 0 a z)).add
    (((dirichlet h q).ay (x-a) z).mul (wellD_analytic 0 a z))
  av x z := (((neumann h q).av (x-a) z).mul (well_analytic 0 a z)).add
    (((dirichlet h q).av (x-a) z).mul (wellD_analytic 0 a z))

/-- Regular transfer on the common well and barrier. The continuation used
here beyond the barrier can be replaced at the exit by either free or cap
boundary conditions with exactly the same Cauchy data. -/
def regular {U : ℝ→ℝ} (h : FiniteProfile U) (a q : ℝ) : Column (potential U a q) :=
  joinColumn a free (barrier h a q)
    (fun z => by simp [free,barrier,(neumann_initial h q z).1,(dirichlet_initial h q z).1])
    (fun z => by simp [free,barrier,(neumann_initial h q z).2,(dirichlet_initial h q z).2])

theorem regular_well {U : ℝ→ℝ} (h : FiniteProfile U) {a x : ℝ} (hx : x<a) (q : ℝ) (z : ℂ) :
    (regular h a q).y z x = well 0 x z ∧ (regular h a q).v z x = wellD 0 x z := by
  simp [regular,joinColumn,join,not_le.mpr hx,free]

theorem regular_wall {U : ℝ→ℝ} (h : FiniteProfile U) {a : ℝ} (ha : 0<a) (q : ℝ) (z : ℂ) :
    (regular h a q).y z 0 = 0 ∧ (regular h a q).v z 0 = 1 := by
  rw [(regular_well h ha q z).1,(regular_well h ha q z).2,well,wellD,
    energyBarrierSine_eq _ (energySqrt_sq _), energyBarrierCosine_eq _ (energySqrt_sq _)]
  simp [sinhOverK]

theorem regular_exit {U : ℝ→ℝ} (h : FiniteProfile U) (a : ℝ) {D : ℝ} (hD : 0≤D)
    (q : ℝ) (z : ℂ) :
    (regular h a q).y z (a+D) = (neumann h q).y z D*well 0 a z +
      (dirichlet h q).y z D*wellD 0 a z ∧
    (regular h a q).v z (a+D) = (neumann h q).v z D*well 0 a z +
      (dirichlet h q).v z D*wellD 0 a z := by
  simp [regular,joinColumn,join,barrier,le_add_of_nonneg_right hD]

end ABCFormal.ProfileWall
