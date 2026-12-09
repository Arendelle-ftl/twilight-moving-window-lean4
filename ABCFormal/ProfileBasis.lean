import ABCFormal.ProfileTransfer
import ABCFormal.ProfilePole

/-! The Wronskian and reality identities of the actual finite-jump
Schrödinger transfer. These identities include all interface conditions. -/
noncomputable section
namespace ABCFormal.ProfileBasis
open Complex Set Filter ABCFormal.ProfileTransfer
open scoped Topology ComplexConjugate

structure State (V : ℝ → ℝ) (z : ℂ) where
  y : ℝ→ℂ
  v : ℝ→ℂ
  cy : Continuous y
  cv : Continuous v
  dy : ∀ x, HasDerivWithinAt y (v x) (Ici x) x
  dv : ∀ x, HasDerivWithinAt v (((V x:ℂ)-z)*y x) (Ici x) x

def state {V : ℝ→ℝ} (u : Column V) (z : ℂ) : State V z :=
  ⟨u.y z,u.v z,u.cy z,u.cv z,u.dy z,u.dv z⟩

def conjugate {V : ℝ→ℝ} {z : ℂ} (u : State V z) : State V (conj z) where
  y x := conj (u.y x)
  v x := conj (u.v x)
  cy := Complex.continuous_conj.comp u.cy
  cv := Complex.continuous_conj.comp u.cv
  dy x := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x (u.dy x)
  dv x := by
    have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x (u.dv x)
    simpa [Function.comp_def] using h

def wedge {V : ℝ→ℝ} {z : ℂ} (f g : State V z) (x : ℝ) := f.y x*g.v x-f.v x*g.y x

theorem wedge_constant {V : ℝ→ℝ} {z : ℂ} (f g : State V z) {x : ℝ} (hx : 0≤x) :
    wedge f g x=wedge f g 0 := by
  apply constant_of_has_deriv_right_zero (f.cy.mul g.cv |>.sub (f.cv.mul g.cy) |>.continuousOn)
    (fun t _ => (((f.dy t).mul (g.dv t)).sub ((f.dv t).mul (g.dy t))).congr_deriv (by ring))
    x (show x∈Icc 0 x from ⟨hx,le_rfl⟩)

theorem represent {V : ℝ→ℝ} {z : ℂ} (f g u : State V z)
    (hf : f.y 0=1 ∧ f.v 0=0) (hg : g.y 0=0 ∧ g.v 0=1) {x : ℝ} (hx : 0≤x) :
    u.y x = u.y 0*f.y x+u.v 0*g.y x ∧ u.v x = u.y 0*f.v x+u.v 0*g.v x := by
  have W := wedge_constant f g hx
  have A := wedge_constant u g hx
  have B := wedge_constant f u hx
  simp only [wedge,hf.1,hf.2,hg.1,hg.2,zero_mul,mul_zero,one_mul,mul_one,
    sub_zero] at W A B
  constructor
  · linear_combination -(u.y x)*W+f.y x*A+g.y x*B
  · linear_combination -(u.v x)*W+f.v x*A+g.v x*B

def entries {V : ℝ→ℝ→ℝ} (f g : ∀ q, Column (V q)) (d : ℝ) : ProfilePole.Entries where
  A q p := (f q).y (p^2) d
  B q p := (g q).y (p^2) d
  C q p := (f q).v (p^2) d
  D q p := (g q).v (p^2) d

theorem realTransfer {V : ℝ→ℝ→ℝ} (f g : ∀ q, Column (V q))
    (hf : ∀ q z, (f q).y z 0=1 ∧ (f q).v z 0=0)
    (hg : ∀ q z, (g q).y z 0=0 ∧ (g q).v z 0=1) {d : ℝ} (hd : 0≤d) :
    ProfilePole.RealTransfer (entries f g d) := by
  have det (q : ℝ) (z : ℂ) := wedge_constant (state (f q) z) (state (g q) z) hd
  have f_real (q : ℝ) (z : ℂ) := represent (state (f q) (conj z)) (state (g q) (conj z))
    (conjugate (state (f q) z)) (hf q _) (hg q _) hd
  have g_real (q : ℝ) (z : ℂ) := represent (state (f q) (conj z)) (state (g q) (conj z))
    (conjugate (state (g q) z)) (hf q _) (hg q _) hd
  constructor
  · intro q p
    simpa [wedge,state,entries,(hf q _).1,(hf q _).2,(hg q _).1,(hg q _).2,mul_comm] using det q (p^2)
  · intro q p
    change (f q).y ((conj p)^2) d = conj ((f q).y (p^2) d)
    rw [← map_pow (starRingEnd ℂ) p 2]
    simpa only [state,conjugate,(hf q _).1,(hf q _).2,map_one,map_zero,zero_mul,one_mul,zero_add,add_zero] using (f_real q (p^2)).1.symm
  · intro q p
    change (g q).y ((conj p)^2) d = conj ((g q).y (p^2) d)
    rw [← map_pow (starRingEnd ℂ) p 2]
    simpa only [state,conjugate,(hg q _).1,(hg q _).2,map_one,map_zero,zero_mul,one_mul,zero_add,add_zero] using (g_real q (p^2)).1.symm
  · intro q p
    change (f q).v ((conj p)^2) d = conj ((f q).v (p^2) d)
    rw [← map_pow (starRingEnd ℂ) p 2]
    simpa only [state,conjugate,(hf q _).1,(hf q _).2,map_one,map_zero,zero_mul,one_mul,zero_add,add_zero] using (f_real q (p^2)).2.symm
  · intro q p
    change (g q).v ((conj p)^2) d = conj ((g q).v (p^2) d)
    rw [← map_pow (starRingEnd ℂ) p 2]
    simpa only [state,conjugate,(hg q _).1,(hg q _).2,map_one,map_zero,zero_mul,one_mul,zero_add,add_zero] using (g_real q (p^2)).2.symm

theorem normalizedWall_diff {V : ℝ→ℝ→ℝ} (f g : ∀ q, Column (V q)) (d a : ℝ)
    (K : ℝ→ℝ) (q : ℝ) :
    Differentiable ℂ (ProfilePole.normalizedWall (entries f g d) K a q) := by
  intro p
  have s : AnalyticAt ℂ (fun w : ℂ => w^2) p := analyticAt_id.pow _
  have dA := (((f q).ay d (p^2)).comp (f:=fun w : ℂ => w^2) s).differentiableAt
  have dB := (((g q).ay d (p^2)).comp (f:=fun w : ℂ => w^2) s).differentiableAt
  have dC := (((f q).av d (p^2)).comp (f:=fun w : ℂ => w^2) s).differentiableAt
  have dD := (((g q).av d (p^2)).comp (f:=fun w : ℂ => w^2) s).differentiableAt
  have du := ((differentiableAt_id (x:=p)).mul_const (a:ℂ)).csin
  have dv := (differentiableAt_id (x:=p)).mul (differentiableAt_id.mul_const (a:ℂ)).ccos
  exact (((dC.mul du).add (dD.mul dv)).sub (((differentiableAt_id.const_mul I).mul
    ((dA.mul du).add (dB.mul dv))))).div_const _

def dirichlet {U : ℝ → ℝ} (h : FiniteProfile U) (q : ℝ) :
    Column (fun x => q^2*U x) :=
  Classical.choose ((h.scale (q^2)).column 0 (fun _ => 0) (fun _ => 1)
    (fun _ => analyticAt_const) (fun _ => analyticAt_const))

theorem dirichlet_initial {U : ℝ → ℝ} (h : FiniteProfile U) (q : ℝ) (z : ℂ) :
    (dirichlet h q).y z 0 = 0 ∧ (dirichlet h q).v z 0 = 1 :=
  Classical.choose_spec ((h.scale (q^2)).column 0 (fun _ => 0) (fun _ => 1)
    (fun _ => analyticAt_const) (fun _ => analyticAt_const)) z

end ABCFormal.ProfileBasis
