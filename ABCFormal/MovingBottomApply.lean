import ABCFormal.MovingBottomSlab

noncomputable section
namespace ABCFormal.MovingBottom
open Set Filter Complex MeasureTheory ProfileBox ProfileBasis ProfileTransfer ProfileEndpoint
open ProfileModel ProfileModel.Barrier ProfileCap ProfilePoleCap
open scoped Topology Interval

def bottom (E δ : ℝ) := (E:ℂ) - (δ:ℂ)*I
@[simp] theorem bottom_re (E δ : ℝ) : (bottom E δ).re = E := by simp [bottom]
@[simp] theorem bottom_im (E δ : ℝ) : (bottom E δ).im = -δ := by simp [bottom]

/-- Nonvanishing is carried explicitly because inversion is total in Lean. -/
def pairBound (B : Barrier) (q : ℝ) (z : ℂ) (H : ℝ) : Prop :=
  let p := rootEnergy z
  B.jost q p ≠ 0 ∧ B.jost q (-p) ≠ 0 ∧ ‖(B.jost q p)⁻¹‖≤H ∧ ‖(B.jost q (-p))⁻¹‖≤H

theorem box_point (B : Barrier) {q x C H m : ℝ} {z : ℂ}
    (hJ : pairBound B q z H) (hu : ‖rootEnergy z*Square.well 0 x z‖≤C)
    (hv : ‖projection B.a z‖ ≤ C*m) :
    ‖rootEnergy z*B.multiplier q x z‖ ≤ C*(C*m)*H*H/Real.pi := by
  let p := rootEnergy z
  let F := B.jost q p
  let G := B.jost q (-p)
  have hpair := pair (neumann B.finite q) (dirichlet B.finite q) B.a B.d p
  have hs : p^2=z := Twilight.energySqrt_sq z
  rw [hs] at hpair
  have heq : rootEnergy z*B.multiplier q x z =
      (p*Square.well 0 x z)*projection B.a z*F⁻¹*G⁻¹/(Real.pi:ℂ) := by
    unfold multiplier density
    change F*G = _ at hpair
    rw [←hpair]
    dsimp only [p]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [heq,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  have hC := (norm_nonneg _).trans hu
  have hm := (norm_nonneg _).trans hv
  have hH := (norm_nonneg _).trans hJ.2.2.1
  exact mul_le_mul (mul_le_mul (mul_le_mul hu hv (norm_nonneg _) hC) hJ.2.2.1 (norm_nonneg _)
    (mul_nonneg hC hm)) hJ.2.2.2 (norm_nonneg _) (mul_nonneg (mul_nonneg hC hm) hH)

theorem cap_point (B : Barrier) {e h : ℝ→ℝ} {q x C H A m : ℝ} {z : ℂ}
    (hr : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0)
    (hJ : pairBound B q z H) (hu : ‖rootEnergy z*Square.well 0 x z‖≤C)
    (hv : ‖Square.well 0 x z‖≤C) (hd : ((e q:ℂ)-z)*((h q:ℂ)^2+z) ≠ 0)
    (hden : ‖(((e q:ℂ)-z)*((h q:ℂ)^2+z))⁻¹‖ ≤ m)
    (hW : ‖capWeight B e h q‖*(1+|h q|) ≤ A) :
    ‖rootEnergy z*B.capMultiplier e h q x z‖ ≤ C*H*A*m/Real.pi := by
  let f := neumann B.finite q
  let g := dirichlet B.finite q
  let p := rootEnergy z
  let Y := exitY f g B.a B.d z
  let D := exitD f g B.a B.d z
  let u := Square.well 0 x z
  let d := ((e q:ℂ)-z)*((h q:ℂ)^2+z)
  have hs : p^2=z := Twilight.energySqrt_sq z
  have hF : B.jost q p = D-I*p*Y := by unfold Barrier.jost ProfileEndpoint.jost; rw [hs]
  have hG : B.jost q (-p) = D+I*p*Y := by unfold Barrier.jost ProfileEndpoint.jost; rw [neg_sq,hs]; ring
  have hpair := pair f g B.a B.d p
  change B.jost q p * B.jost q (-p) = _ at hpair
  rw [hs,hF,hG] at hpair
  change B.jost q p≠0 ∧ B.jost q (-p)≠0 ∧ ‖(B.jost q p)⁻¹‖≤H ∧ ‖(B.jost q (-p))⁻¹‖≤H at hJ
  rw [hF,hG] at hJ
  have hden' : (h q:ℂ)^2+z ≠ 0 := right_ne_zero_of_mul hd
  have hrb := cap_pairing B hr z hden'
  have hS : B.capEnergy e h q z = capWeight B e h q*((h q:ℂ)*Y+D)*d⁻¹ := by
    rw [←div_eq_mul_inv,eq_div_iff hd]
    simpa only [d,mul_comm (B.capEnergy e h q z)] using hrb
  let T := p*u*((h q:ℂ)*Y+D)/((D-I*p*Y)*(D+I*p*Y))
  have hbound : ‖T‖ ≤ (‖p*u‖+|h q| *‖u‖)*H := by
    simpa only [T,Complex.norm_real,Real.norm_eq_abs] using
      (robin_cancel (h:=(h q:ℂ)) (u:=u) hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2)
  have heq : rootEnergy z*B.capMultiplier e h q x z =
      T*capWeight B e h q*d⁻¹/(Real.pi:ℂ) := by
    unfold capMultiplier sourceDensity
    rw [←hpair,hS]
    dsimp only [T,u,p]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [heq,norm_div,norm_mul,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  have hH := (norm_nonneg _).trans hJ.2.2.1
  have hC := (norm_nonneg _).trans hu
  have hb := mul_le_mul_of_nonneg_right (add_le_add hu (mul_le_mul_of_nonneg_left hv (abs_nonneg (h q)))) hH
  have hW' := mul_le_mul_of_nonneg_left hW (mul_nonneg hC hH)
  have h' : ‖T‖*‖capWeight B e h q‖ ≤ C*H*A := by
    calc _ ≤ ((C+|h q| *C)*H)*‖capWeight B e h q‖ :=
           mul_le_mul_of_nonneg_right (hbound.trans hb) (norm_nonneg _)
         _ = C*H*(‖capWeight B e h q‖*(1+|h q|)) := by ring
         _ ≤ _ := hW'
  exact mul_le_mul h' hden (norm_nonneg _) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h')

/-- The exterior norm of the capped state costs at most one power of the
zero-energy transfer, even when the capped energy varies with q. -/
theorem capWeight_eventually (B : Barrier) {k : ℝ→ℝ} {vc : ℝ} (hvc : 0<vc)
    (g : B.CappedGround vc k) :
    let e := fun q => k q^2
    let h := fun q => rootH vc q (k q)
    ∀ᶠ q in atTop, ‖capWeight B e h q‖*(1+|h q|) ≤ B.K q := by
  let e := fun q => k q^2
  let h := fun q => rootH vc q (k q)
  change ∀ᶠ q in atTop, ‖capWeight B e h q‖*(1+|h q|) ≤ B.K q
  filter_upwards [g.mode,polynomial_le_transfer B 5,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (vc*(1+Real.sqrt vc)^2)] with q hm hK hq hq'
  obtain ⟨_,hh,he,_,_,hy⟩ := hm
  have hq0 := zero_lt_one.trans_le hq
  have hh' : 0<h q := hh
  have he' : (h q)^2+e q=q^2*vc := he
  have hWeight := capWeight_bound B (e:=e) (h:=h) hh' hy
  rw [he',abs_of_nonneg (mul_nonneg (sq_nonneg q) hvc.le)] at hWeight
  have hs : Real.sqrt (2*h q) ≤ 1+h q := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg (h q)])
  have hhq : h q ≤ q*Real.sqrt vc := by
    have h0 : 0≤e q := sq_nonneg _
    nlinarith [Real.sq_sqrt hvc.le,sq_nonneg (h q),mul_nonneg hq0.le (Real.sqrt_nonneg vc),
      (show (q*Real.sqrt vc)^2=q^2*vc by rw [mul_pow,Real.sq_sqrt hvc.le])]
  have hlin : 1+h q ≤ q*(1+Real.sqrt vc) := by linarith
  rw [abs_of_pos hh']
  calc _ ≤ q^2*vc*Real.sqrt (2*h q)*(1+h q) :=
           mul_le_mul_of_nonneg_right hWeight (by positivity)
       _ ≤ q^2*vc*((1+h q)*(1+h q)) := by rw [←mul_assoc]; gcongr
       _ ≤ q^2*vc*((q*(1+Real.sqrt vc))*(q*(1+Real.sqrt vc))) := by gcongr
       _ = q^4*(vc*(1+Real.sqrt vc)^2) := by ring
       _ ≤ q^4*q := mul_le_mul_of_nonneg_left hq' (by positivity)
       _ ≤ B.K q := by simpa [pow_succ] using hK

end ABCFormal.MovingBottom
