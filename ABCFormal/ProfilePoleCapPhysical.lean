import ABCFormal.ProfilePoleCapState

/-! A ground-state certificate for the very same half-line source used
in the transfer-derived twilight envelope. -/
noncomputable section
namespace ABCFormal.ProfilePoleCap
open Set Filter Real MeasureTheory ProfileTransfer ProfileBasis ProfileWall
open scoped Topology Interval

theorem shifted_profile {U : ℝ → ℝ} (H : FiniteProfile U) (a : ℝ) :
    FiniteProfile (fun x => U (x-a)) := by
  induction H with
  | smooth hc => exact .smooth (hc.comp (continuous_id.sub continuous_const))
  | @glue U V b hu hv ih =>
    convert FiniteProfile.glue (b+a) ih (hv.comp (continuous_id.sub (continuous_const (y:=a)))) using 1
    ext x
    simp only [Function.comp_apply]
    split_ifs <;> first | rfl | linarith

theorem patch_profile {U V : ℝ → ℝ} (hU : FiniteProfile U) (hV : FiniteProfile V) (a : ℝ) :
    FiniteProfile (continueAt a U V) := by
  induction hV with
  | smooth hc => exact FiniteProfile.glue a hU hc
  | @glue V W b hv hw ih =>
    by_cases hab : a≤b
    · convert FiniteProfile.glue b ih hw using 1
      ext x
      dsimp [continueAt]
      split_ifs <;> first | rfl | omega | linarith
    · convert FiniteProfile.glue a hU hw using 1
      ext x
      dsimp [continueAt]
      split_ifs <;> first | rfl | linarith

namespace BarrierWave
variable (B : ProfileModel.Barrier)
def potential (vc q x : ℝ) := continueAt (B.a+B.d) (ProfileWall.potential B.U B.a q) (fun _ => q^2*vc) x
def interior (q k x : ℝ) := ((B.regular q).y (k^2:ℝ) x).re
def interiorSlope (q k x : ℝ) := ((B.regular q).v (k^2:ℝ) x).re
def outside (vc q k x : ℝ) := interior B q k (B.a+B.d)*exp (-(rootH vc q k)*(x-(B.a+B.d)))
def wave (vc q k : ℝ) := continueAt (B.a+B.d) (interior B q k) (outside B vc q k)
def velocity (vc q k : ℝ) := continueAt (B.a+B.d) (interiorSlope B q k)
    (fun x => -(rootH vc q k)*outside B vc q k x)

theorem interior_real {q k : ℝ} (hk : k ≠ 0) {x : ℝ} :
    ((interior B q k x:ℝ):ℂ)=(B.regular q).y (k^2:ℝ) x := by
  by_cases h : x<B.a
  · change ((((ProfileWall.regular B.finite B.a q).y (k^2:ℝ) x).re:ℝ):ℂ)=_
    rw [(regular_well B.finite h q _).1,(real_well hk x).1,Complex.ofReal_re]
    exact ((regular_well B.finite h q _).1.trans (real_well hk x).1).symm
  · have hxa : 0≤x-B.a := by linarith
    have hy := (regular_barrier_data B.finite hk B.a q hxa).1
    rw [add_sub_cancel] at hy
    change (((ProfileWall.regular B.finite B.a q).y (k^2:ℝ) x).re:ℂ)=(ProfileWall.regular B.finite B.a q).y _ _
    rw [hy,Complex.ofReal_re]

/-- A certified normalized nodeless eigenfunction of the concrete capped
potential. Its scale agrees with the source used for the full overlap. -/
theorem physical_state {q k vc : ℝ} (hk : k ≠ 0) (hh : 0<rootH vc q k)
    (hc : (rootH vc q k)^2+k^2=q^2*vc)
    (hw : ∀ x∈Ioc 0 B.a, 0<sin (k*x)/k)
    (hb : ∀ x∈Icc 0 B.d, 0<capValue B.finite B.a q k x)
    (hr : capSlope B.finite B.a q k B.d+rootH vc q k*capValue B.finite B.a q k B.d=0) :
    let M := B.capMass (fun _ => k^2) (fun _ => rootH vc q k) q
    let N := (Real.sqrt M)⁻¹
    (∫ x in Ioi (0:ℝ),wave B vc q k x^2) = M ∧ 0<N ∧
      CapState (potential B vc q) (k^2) (fun x => N*wave B vc q k x) (fun x => N*velocity B vc q k x) := by
  let b := B.a+B.d
  let C := B.regular q
  let u := interior B q k
  let v := interiorSlope B q k
  have hV : FiniteProfile (ProfileWall.potential B.U B.a q) :=
    patch_profile (FiniteProfile.smooth (continuous_const (y:=(0:ℝ))))
      ((shifted_profile B.finite B.a).scale (q^2)) B.a
  have hp : ∀ x∈Ioc 0 b, 0<u x := fun x hx => regular_interior_pos B.finite hk hw hb hx
  have hu (x : ℝ) (_ : 0<x) : HasDerivWithinAt u (v x) (Ioi x) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x ((C.dy (k^2:ℝ) x).mono Ioi_subset_Ici_self)
  have hv (x : ℝ) (_ : 0<x) : HasDerivWithinAt v ((ProfileWall.potential B.U B.a q x-k^2)*u x) (Ioi x) x := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x ((C.dv (k^2:ℝ) x).mono Ioi_subset_Ici_self)
    simpa only [u, v, interior, interiorSlope, C, Function.comp_def, Complex.reCLM_apply,
      ← Complex.ofReal_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using! h
  have h0 : u 0=0 := by simp [u,interior,ProfileModel.Barrier.regular,(regular_wall B.finite B.well_pos _ _).1]
  have he := regular_exit_robin B.finite hk B.width_pos.le hb hr
  have hR : v b+rootH vc q k*u b=0 := by
    have eq := congrArg Complex.re he.1
    simpa [v,u,b,interior,interiorSlope,ProfileModel.Barrier.regular,Complex.mul_re] using eq
  obtain ⟨N,hN,heq,hs,hm⟩ := normalize_robin (add_pos B.well_pos B.width_pos) hh hc hV
    (Complex.continuous_re.comp (C.cy (k^2:ℝ))) (Complex.continuous_re.comp (C.cv (k^2:ℝ)))
    hu hv h0 hp hR
  have hn (x : ℝ) (hx : 0≤x) : ‖C.y (k^2:ℝ) x‖^2 = u x^2 := by
    rw [← interior_real B hk,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change (∫ x in Ioi (0:ℝ),wave B vc q k x^2) = (∫ x in (0:ℝ)..b,u x^2)+u b^2/(2*rootH vc q k) at hm
  have hM : (∫ x in Ioi (0:ℝ),wave B vc q k x^2)=
      B.capMass (fun _ => k^2) (fun _ => rootH vc q k) q := by
    rw [hm]
    change _ = (∫ x in (0:ℝ)..b, ‖C.y (k^2:ℝ) x‖^2) + ‖C.y (k^2:ℝ) b‖^2/(2*rootH vc q k)
    rw [← hn b (add_nonneg B.well_pos.le B.width_pos.le)]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    apply (hn x _).symm
    change x∈uIcc 0 (B.a+B.d) at hx
    rw [uIcc_of_le (add_pos B.well_pos B.width_pos).le] at hx
    exact hx.1
  change N=(sqrt (∫ x in Ioi (0:ℝ),wave B vc q k x^2))⁻¹ at heq
  rw [hM] at heq
  refine ⟨hM,?_,?_⟩
  · rw [← heq];exact hN
  · change CapState (potential B vc q) (k^2)
      (fun x => (sqrt (B.capMass (fun _ => k^2) (fun _ => rootH vc q k) q))⁻¹ * wave B vc q k x)
      (fun x => (sqrt (B.capMass (fun _ => k^2) (fun _ => rootH vc q k) q))⁻¹ * velocity B vc q k x)
    rw [← heq]
    exact hs

end BarrierWave
end ABCFormal.ProfilePoleCap
