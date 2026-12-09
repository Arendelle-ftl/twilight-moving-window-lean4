import ABCFormal.ProfileCapWeighted
import ABCFormal.ProfileCapExterior
import ABCFormal.ProfileBoxResidue
import ABCFormal.ProfileBasis

/-! Exact projected Green residue for a capped preparation through a
finite-jump potential. Splitting the kernel at the detector allows both
Lagrange identities to be applied before taking any limit in momentum. -/
noncomputable section
namespace ABCFormal.ProfileCapGreen
open Complex Set Filter MeasureTheory ProfileTransfer ProfileBasis ProfileCap
open scoped Topology Interval

def wall {V : ℝ → ℝ} (u : Column V) (b : ℝ) (p : ℂ) := u.v (p^2) b-I*p*u.y (p^2) b
def originSlope {V : ℝ → ℝ} (n : Column V) (b : ℝ) (p : ℂ) := I*p*n.y (p^2) b-n.v (p^2) b

def outgoing {V : ℝ → ℝ} (n u : Column V) (b : ℝ) (p : ℂ) : State V (p^2) where
  y x := wall u b p*n.y (p^2) x+originSlope n b p*u.y (p^2) x
  v x := wall u b p*n.v (p^2) x+originSlope n b p*u.v (p^2) x
  cy := (continuous_const.mul (n.cy _)).add (continuous_const.mul (u.cy _))
  cv := (continuous_const.mul (n.cv _)).add (continuous_const.mul (u.cv _))
  dy x := ((n.dy _ x).const_mul _).add ((u.dy _ x).const_mul _)
  dv x := (((n.dv _ x).const_mul _).add ((u.dv _ x).const_mul _)).congr_deriv (by ring)

theorem exit_data {V : ℝ → ℝ} {n u : Column V} {b : ℝ} (hb : 0≤b)
    (hn : ∀ z, n.y z 0=1 ∧ n.v z 0=0) (hu : ∀ z, u.y z 0=0 ∧ u.v z 0=1) (p : ℂ) :
    (outgoing n u b p).y b=1 ∧ (outgoing n u b p).v b=I*p := by
  have W := wedge_constant (state n (p^2)) (state u (p^2)) hb
  simp only [state,wedge,(hn _).1,(hn _).2,(hu _).1,(hu _).2,mul_one,zero_mul,sub_zero] at W
  constructor
  · dsimp [outgoing,wall,originSlope]
    linear_combination W
  · dsimp [outgoing,wall,originSlope]
    linear_combination I*p*W

private theorem interval_pair {V : ℝ→ℝ} {z e : ℂ} (f : State V z) (g : State V e)
    {x y : ℝ} (hxy : x≤y) :
    (e-z)*(∫ t in x..y, f.y t*g.y t) =
      (f.v y*g.y y-f.y y*g.v y)-(f.v x*g.y x-f.y x*g.v x) := by
  have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy
    ((f.cv.mul g.cy).sub (f.cy.mul g.cv)).continuousOn (f':=fun t => (e-z)*(f.y t*g.y t))
    (fun t _ => ((((f.dv t).mul (g.dy t)).sub ((f.dy t).mul (g.dv t))).mono
      Ioi_subset_Ici_self).congr_deriv (by ring))
    ((continuous_const.mul (f.cy.mul g.cy)).intervalIntegrable _ _)
  rwa [intervalIntegral.integral_const_mul] at H

/-- The matched point-to-source Green function. The two integrals use the
correct relative order of the detector and source coordinates. The last
integral is the unrestricted exponential cap tail beyond b. -/
def projected {V : ℝ→ℝ} (n u : Column V) (b x : ℝ) (e : ℂ) (h : ℝ) (p : ℂ) : ℂ :=
  let o := outgoing n u b p
  (o.y x*(∫ t in (0:ℝ)..x, u.y (p^2) t*u.y e t)
    + u.y (p^2) x*(∫ t in x..b, o.y t*u.y e t)
    + u.y (p^2) x*(∫ t in Ioi (0:ℝ), u.y e b*Complex.exp (I*p*t)*(Real.exp (-(h*t)):ℂ))) /
    wall u b p

/-- Exact evaluation by the inhomogeneous cap boundary condition. -/
theorem projected_eq {V : ℝ → ℝ} {n u : Column V} {b x h : ℝ} {e p : ℂ} (hx : x∈Icc 0 b)
    (hn : ∀ z, n.y z 0=1 ∧ n.v z 0=0) (hu : ∀ z, u.y z 0=0 ∧ u.v z 0=1)
    (hRobin : u.v e b= -(h:ℂ)*u.y e b) (hdom : 0<h+p.im) (he : e≠p^2) :
    projected n u b x e h p =
    ((wall u b p*u.y e x+u.y (p^2) x*u.y e b*((h:ℂ)^2+e)/((h:ℂ)-I*p))/(e-p^2)) /
      wall u b p := by
  let U := state u (p^2)
  let G := state u e
  let O := outgoing n u b p
  have W := wedge_constant O U hx.1
  have hleft := interval_pair U G hx.1
  have hright := interval_pair O G hx.2
  obtain ⟨h1,h2⟩ := exit_data (hx.1.trans hx.2) hn hu p
  change O.y b=1 at h1
  change O.v b=I*p at h2
  simp only [U,G,state,(hu (p^2)).1,(hu (p^2)).2,(hu e).1,zero_mul,mul_zero,sub_zero] at hleft
  simp only [G,state,hRobin,h1,h2,one_mul] at hright
  have W0 : O.y 0 = wall u b p := by simp [O,outgoing,(hn _).1,(hu _).1]
  simp only [wedge,U,state,(hu _).1,(hu _).2,W0,mul_zero,mul_one,sub_zero] at W
  have hd : (h:ℂ)-I*p≠0 := by intro H; have H' := congrArg Complex.re H; simp at H'; linarith
  have ht := ProfileCap.damped_plane (u.y e b) p hdom
  unfold projected
  rw [ht.2]
  apply congrArg (fun t : ℂ => t/wall u b p)
  apply (eq_div_iff (sub_ne_zero.mpr he)).mpr
  change (O.y x * _ + u.y _ x * _ + _) * _ = _
  apply mul_right_cancel₀ hd
  have htail := div_mul_cancel₀ (u.y e b) hd
  have hnum := div_mul_cancel₀ (u.y (p^2) x * u.y e b * ((h:ℂ)^2 + e)) hd
  linear_combination ((h:ℂ)-I*p)*O.y x*hleft + ((h:ℂ)-I*p)*u.y (p^2) x*hright
    + ((h:ℂ)-I*p)*u.y e x*W - ((p:ℂ)^2*u.y (p^2) x*u.y e b)*Complex.I_sq
    + u.y (p^2) x * (e-p^2) * htail - hnum

theorem wall_diff {V : ℝ→ℝ} (u : Column V) (b : ℝ) (p : ℂ) : DifferentiableAt ℂ (wall u b) p :=
  (((u.av b _).comp (analyticAt_id.pow 2)).sub
    ((analyticAt_const.mul analyticAt_id).mul ((u.ay b _).comp (analyticAt_id.pow 2)))).differentiableAt

end ABCFormal.ProfileCapGreen
