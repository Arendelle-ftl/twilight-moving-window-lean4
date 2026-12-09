import ABCFormal.ProfilePoleCapPhysical

/-! The normalized positive solution attains its ground energy. The
finite-jump potential only enters via right derivatives and local integrability. -/
noncomputable section
namespace ABCFormal.ProfilePoleCap
open Set Filter Real MeasureTheory ProfileTransfer
open scoped Topology Interval

theorem CapState.expectation {V u v : ℝ→ℝ} {E h m b : ℝ} (S : CapState V E u v)
    (H : FiniteProfile V) (hb : 0≤b)
    (ext : ∀ x>b, V x=m ∧ v x= -h*u x)
    (hu : Tendsto u atTop (𝓝 0)) :
    IntegrableOn (fun x => v x^2) (Ioi 0) ∧
    IntegrableOn (fun x => V x*u x^2) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ),v x^2+V x*u x^2)=E := by
  have hi := S.squareIntegrable.mono_set (Ioi_subset_Ioi hb)
  have vi : IntegrableOn (fun x => v x^2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hb,integrableOn_union]
    refine ⟨((S.cv.pow 2).intervalIntegrable ..).1,(hi.const_mul ((-h)^2)).congr ?_⟩
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [(ext x hx).2,mul_pow]
  have vp : IntegrableOn (fun x => V x*u x^2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hb,integrableOn_union]
    refine ⟨((H.intervalIntegrable 0 b).mul_continuousOn (S.cu.pow 2).continuousOn).1,
      (hi.const_mul m).congr ?_⟩
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [(ext x hx).1]
  refine ⟨vi,vp,?_⟩
  let I := fun x => v x^2+V x*u x^2-E*u x^2
  have hE := S.squareIntegrable.const_mul E
  have hI : IntegrableOn I (Ioi 0) := (vi.add vp).sub hE
  have hlim := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hI (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have hv : Tendsto v atTop (𝓝 0) := by
    apply (by simpa using hu.const_mul (-h) : Tendsto (fun x => -h*u x) atTop (𝓝 0)).congr'
    exact (eventually_gt_atTop b).mono fun x hx => (ext x hx).2.symm
  have hz := hu.mul hv
  rw [zero_mul] at hz
  have eq : ∀ᶠ R : ℝ in atTop, u R*v R = ∫ x in (0:ℝ)..R,I x := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f:=fun x => u x*v x)
      (f':=I) hR (S.cu.mul S.cv).continuousOn
      (fun x hx => ((S.du x hx.1).mul (S.dv x hx.1)).congr_deriv (by dsimp [I]; ring))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (hI.mono_set Ioc_subset_Ioi_self))
    simpa only [S.wall,zero_mul,sub_zero] using H.symm
  have h0 := tendsto_nhds_unique hlim (hz.congr' eq)
  dsimp [I] at h0
  have Iuv : IntegrableOn (fun x => v x^2+V x*u x^2) (Ioi 0) := vi.add vp
  rw [integral_sub Iuv hE,integral_const_mul,S.normalized,mul_one] at h0
  exact sub_eq_zero.mp h0

namespace BarrierWave
/-- The value of the whole normalized Rayleigh form in the selected mode.
Combined with physical_state.variational this is the ground-state certificate. -/
theorem physical_expectation (B : ProfileModel.Barrier) {q k vc : ℝ} (hk : k ≠ 0)
    (hh : 0<rootH vc q k) (hc : (rootH vc q k)^2+k^2=q^2*vc)
    (hw : ∀ x∈Ioc 0 B.a, 0<sin (k*x)/k)
    (hb : ∀ x∈Icc 0 B.d, 0<capValue B.finite B.a q k x)
    (hr : capSlope B.finite B.a q k B.d+rootH vc q k*capValue B.finite B.a q k B.d=0) :
    let M := B.capMass (fun _ => k^2) (fun _ => rootH vc q k) q
    let N := (Real.sqrt M)⁻¹
    (∫ x in Ioi (0:ℝ),(N*velocity B vc q k x)^2+potential B vc q x*(N*wave B vc q k x)^2) = k^2 := by
  let b := B.a+B.d
  let m := rootH vc q k
  let N := (sqrt (B.capMass (fun _ => k^2) (fun _ => m) q))⁻¹
  let u := fun x => N*wave B vc q k x
  let v := fun x => N*velocity B vc q k x
  have S : CapState (potential B vc q) (k^2) u v := (physical_state B hk hh hc hw hb hr).2.2
  have hV : FiniteProfile (potential B vc q) := FiniteProfile.glue b
    (patch_profile (FiniteProfile.smooth (continuous_const (y:=(0:ℝ))))
      ((shifted_profile B.finite B.a).scale (q^2)) B.a) continuous_const
  have e (x : ℝ) (hx : b<x) : potential B vc q x=q^2*vc ∧ v x= -m*u x := by
    dsimp only [potential,v,u,velocity,wave]
    rw [show B.a+B.d=b by rfl]
    simp only [continueAt,ite_eq_left hx.le]
    exact ⟨trivial, by ring⟩
  have dec : Tendsto u atTop (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ => x-b) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-b) (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    have hy := Real.tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg (neg_neg_of_pos hh))
    have hz := (hy.const_mul (interior B q k b)).const_mul N
    simp only [mul_zero] at hz
    apply hz.congr'
    filter_upwards [eventually_ge_atTop b] with x hxb
    simp [u,wave,continueAt, outside, b, show B.a+B.d≤x from hxb]
  exact (S.expectation hV (add_pos B.well_pos B.width_pos).le e dec).2.2

end BarrierWave
end ABCFormal.ProfilePoleCap
