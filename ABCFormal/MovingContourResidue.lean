import ABCFormal.MovingContour
import ABCFormal.ProfileIdentification

/-! Identification of the energy pole found by the full contour deformation
with the physical one-sided Green residue. Both preparations use the same
Wronskian and the same physical branch of the square root. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Set Filter MeasureTheory Complex ProfileEndpoint ProfileTransfer ProfileBasis ProfileBox MovingContour
open scoped Topology Interval

variable (B : Barrier)

def energyDen (q : ℝ) : ℂ → ℂ := delta (neumann B.finite q) (dirichlet B.finite q) B.a B.d

def energyNum (x : ℝ) (J : ℂ → ℂ) (z : ℂ) : ℂ := rootEnergy z * Square.well 0 x z * J z / (Real.pi : ℂ)

private theorem jost_entire (q : ℝ) (p : ℂ) : AnalyticAt ℂ (B.jost q) p := by
  let f := neumann B.finite q
  let g := dirichlet B.finite q
  have hu := ((f.ay B.d (p^2)).mul (Square.well_analytic 0 B.a (p^2))).add
    ((g.ay B.d (p^2)).mul (Square.wellD_analytic 0 B.a (p^2)))
  have hv := ((f.av B.d (p^2)).mul (Square.well_analytic 0 B.a (p^2))).add
    ((g.av B.d (p^2)).mul (Square.wellD_analytic 0 B.a (p^2)))
  have hpow : AnalyticAt ℂ (fun k : ℂ => k^2) p := analyticAt_id.pow 2
  exact (hv.comp (f:=fun k : ℂ => k^2) hpow).sub ((analyticAt_const.mul analyticAt_id).mul (hu.comp (f:=fun k : ℂ => k^2) hpow))

/-- The chain rule, paired Jost factorization, and transfer Wronskian fix
both the sign and Jacobian of the energy residue. -/
theorem energy_pole (q : ℝ) {p : ℂ} (hp : 0 < p.re) (hr : B.wall q p = 0)
    (hs : deriv (B.wall q) p ≠ 0) :
    B.energyDen q (p^2) = 0 ∧ deriv (B.energyDen q) (p^2) ≠ 0 ∧ ∀ x J,
      -(2*(Real.pi:ℂ)*I)*(energyNum x J (p^2) / deriv (B.energyDen q) (p^2)) =
        factor p (B.spatialSlope q p) (deriv (B.wall q) p) * mode p x * J (p^2) := by
  let f := neumann B.finite q
  let g := dirichlet B.finite q
  have hp0 : p ≠ 0 := fun e => by simp [e] at hp
  have he := B.jost_near q hp0
  have hz : B.jost q p = 0 := he.eq_of_nhds.symm.trans hr
  have hd := he.deriv_eq
  have hw := slope_wedge f g B.a B.d p (B.real_transfer.det q p)
  change B.spatialSlope q p*B.jost q (-p)-B.spatialSlope q (-p)*B.jost q p = 2*I*p at hw
  rw [hz, mul_zero, sub_zero] at hw
  have hm : B.jost q (-p) ≠ 0 := fun h => by simp [h,hp0,I_ne_zero] at hw
  have hJ := (B.jost_entire q p).differentiableAt.hasDerivAt
  have hM := ((B.jost_entire q (-p)).differentiableAt.hasDerivAt).comp p ((hasDerivAt_id p).neg)
  have hpair : (fun k => B.jost q k * B.jost q (-k)) = fun k : ℂ => B.energyDen q (k^2) :=
    funext (pair f g B.a B.d)
  have hL := hJ.mul hM
  have hR := ((delta_analytic f g B.a B.d (p^2)).differentiableAt.hasDerivAt).comp p (hasDerivAt_pow 2 p)
  change HasDerivAt (fun k => B.jost q k * B.jost q (-k)) _ p at hL
  rw [hpair] at hL
  have hder : deriv (B.wall q) p * B.jost q (-p) = deriv (B.energyDen q) (p^2) * (2*p) := by
    simpa only [Function.comp_apply, hz, zero_mul, add_zero, ← hd, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, smul_eq_mul, energyDen] using hL.unique hR
  have hsimple : deriv (B.energyDen q) (p^2) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hder
    exact (mul_ne_zero hs hm) hder
  refine ⟨?_,hsimple,?_⟩
  · have h := congrFun hpair p
    simpa only [hz,zero_mul] using h.symm
  intro x J
  have hsqrt : rootEnergy (p^2) = p := by simpa only [rootEnergy,one_div] using Complex.sq_cpow_two_inv hp
  simp only [energyNum,hsqrt,mode_energy,factor]
  have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hSlope : B.spatialSlope q p = I * deriv (B.wall q) p / deriv (B.energyDen q) (p^2) := by
    apply (eq_div_iff hsimple).2
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hp0)
    linear_combination (norm:=ring) deriv (B.wall q) p * hw - B.spatialSlope q p * hder
  rw [hSlope]
  field_simp [hπ,hsimple,hs]

end ABCFormal.ProfileModel.Barrier
