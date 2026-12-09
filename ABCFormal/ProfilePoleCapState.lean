import ABCFormal.ProfilePoleCapNormalize

/-! A positive matched Robin mode on the finite interval extends to a
normalized ground state on the full half-line. The Rayleigh inequality is
proved for the Dirichlet form core. -/
noncomputable section
namespace ABCFormal.ProfilePoleCap
open Set Filter Real MeasureTheory ProfileTransfer ProfileBasis ProfileWall
open scoped Topology Interval

def continueAt (b : ℝ) (f g : ℝ→ℝ) (x : ℝ) := if b≤x then g x else f x

private theorem continue_cont {b : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hm : f b=g b) :
    Continuous (continueAt b f g) :=
  continuous_if_le continuous_const continuous_id hg.continuousOn hf.continuousOn
    (fun x hx => by simpa [← hx] using hm.symm)

private theorem continue_deriv {b x : ℝ} {f g : ℝ→ℝ} {u v : ℝ}
    (hf : HasDerivWithinAt f u (Ioi x) x)
    (hg : HasDerivWithinAt g v (Ioi x) x) :
    HasDerivWithinAt (continueAt b f g) (if b≤x then v else u) (Ioi x) x := by
  by_cases hx : b≤x
  · rw [ite_eq_left hx]
    apply hg.congr_of_eventuallyEq
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [continueAt,hx.trans (le_of_lt hy)]
    simp [continueAt,hx]
  · rw [ite_eq_right hx]
    apply hf.congr_of_eventuallyEq
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge hx))] with y hy
    simp [continueAt,not_le.mpr hy]
    simp [continueAt,hx]

/-- A normalized positive eigenfunction with its exact Cauchy data, full
mass, and comparison with all compactly supported interior C¹ tests. -/
structure CapState (V : ℝ → ℝ) (E : ℝ) (u v : ℝ → ℝ) : Prop where
  cu : Continuous u
  cv : Continuous v
  wall : u 0=0
  positive : ∀ x>0, 0<u x
  du : ∀ x>0, HasDerivWithinAt u (v x) (Ioi x) x
  dv : ∀ x>0, HasDerivWithinAt v ((V x-E)*u x) (Ioi x) x
  squareIntegrable : IntegrableOn (fun x => u x^2) (Ioi 0)
  normalized : (∫ x in Ioi (0:ℝ), u x^2)=1
  variational : ∀ f : ℝ→ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f⊆Ioi 0 →
    E*(∫ x in Ioi (0:ℝ), f x^2) ≤ ∫ x in Ioi (0:ℝ), deriv f x^2 + V x*f x^2

theorem normalize_robin {b h E m : ℝ} (hb : 0<b) (hh : 0<h) (hm : h^2+E=m)
    {g j V : ℝ → ℝ} (hf : FiniteProfile V) (cg : Continuous g) (cj : Continuous j)
    (hg : ∀ x>0, HasDerivWithinAt g (j x) (Ioi x) x)
    (hj : ∀ x>0, HasDerivWithinAt j ((V x-E)*g x) (Ioi x) x)
    (hw : g 0=0) (hpos : ∀ x∈Ioc 0 b, 0<g x) (hR : j b + h*g b=0) :
    let W := continueAt b V (fun _ => m)
    let t := fun x => g b*Real.exp (-h*(x-b))
    let u := continueAt b g t
    let v := continueAt b j (fun x => -h*t x)
    ∃ N : ℝ, 0<N ∧ N=(Real.sqrt (∫ x in Ioi (0:ℝ),u x^2))⁻¹ ∧ CapState W E (fun x => N*u x) (fun x => N*v x) ∧
      (∫ x in Ioi (0:ℝ),u x^2) = (∫ x in (0:ℝ)..b,g x^2) + (g b)^2/(2*h) := by
  let W := continueAt b V (fun _ => m)
  let t := fun x => g b*Real.exp (-h*(x-b))
  let u := continueAt b g t
  let v := continueAt b j (fun x => -h*t x)
  change ∃ N : ℝ, 0<N ∧ N=(Real.sqrt (∫ x in Ioi (0:ℝ),u x^2))⁻¹ ∧ CapState W E (fun x => N*u x) (fun x => N*v x) ∧ _
  have hWF : FiniteProfile W := FiniteProfile.glue b hf continuous_const
  have ht : Continuous t := by dsimp [t]; fun_prop
  have tv : t b=g b := by simp [t]
  have cu : Continuous u := continue_cont cg ht tv.symm
  have cv : Continuous v := continue_cont cj (continuous_const.mul ht) (by rw [tv]; linarith)
  have td x : HasDerivAt t (-h*t x) x := by
    apply ((((hasDerivAt_id x).sub_const b).const_mul (-h)).exp.const_mul (g b)).congr_deriv
    dsimp [t]; ring
  have du (x : ℝ) (hx : 0<x) : HasDerivWithinAt u (v x) (Ioi x) x :=
    continue_deriv (hg x hx) (td x).hasDerivWithinAt
  have dv (x : ℝ) (hx : 0<x) : HasDerivWithinAt v ((W x-E)*u x) (Ioi x) x := by
    apply (continue_deriv (hj x hx) ((td x).const_mul (-h)).hasDerivWithinAt).congr_deriv
    by_cases H : b≤x <;> simp [W,u,continueAt,H]; nlinarith [congrArg (fun y : ℝ => y*t x) hm]
  have hu0 : u 0=0 := by simp [u,continueAt,not_le.mpr hb,hw]
  have hup (x : ℝ) (hx : 0<x) : 0<u x := by
    by_cases h : b≤x
    · simpa [u,continueAt,h,t] using mul_pos (hpos b ⟨hb,le_rfl⟩) (Real.exp_pos (-_ * (x-b)))
    · simpa [u,continueAt,h] using hpos x ⟨hx,(lt_of_not_ge h).le⟩
  have inside (x : ℝ) (hx : x∈Ioc 0 b) : u x=g x := by
    rcases hx.2.lt_or_eq with hl|he
    · simp [u,continueAt,not_le.mpr hl]
    · simp [u,continueAt,he,tv]
  let A := (g b)^2*Real.exp ((2*h)*b)
  have outside (x : ℝ) (hx : b≤x) : u x^2=A*Real.exp ((-(2*h))*x) := by
    simp only [u,continueAt,ite_eq_left hx,t,mul_pow,A]
    rw [pow_two (Real.exp _),← Real.exp_add,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have i1 : IntegrableOn (fun x => u x^2) (Ioc 0 b) := ((cu.pow 2).intervalIntegrable 0 b).1
  have hneg : -(2*h)<0 := by linarith
  have i2 : IntegrableOn (fun x => u x^2) (Ioi b) :=
    ((integrableOn_exp_mul_Ioi hneg b).const_mul A).congr
      ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun x hx => (outside x hx.le).symm)
  have Iu : IntegrableOn (fun x => u x^2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hb.le,integrableOn_union]
    exact ⟨i1,i2⟩
  let M := ∫ x in Ioi (0:ℝ),u x^2
  have hM : 0<M := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun x => sq_nonneg (u x))) Iu).2
    exact ((Measure.measure_Ioo_pos volume).mpr hb).trans_le (measure_mono (fun x (hx : x∈Ioo 0 b) =>
      show x∈Function.support (fun y => u y^2) ∩ Ioi 0 from ⟨pow_ne_zero 2 (hup x hx.1).ne',hx.1⟩))
  let N := (Real.sqrt M)⁻¹
  have hN : 0<N := inv_pos.mpr (Real.sqrt_pos.mpr hM)
  have hscale : (fun x => (N*u x)^2) = fun x => N^2*u x^2 := funext (fun _ => mul_pow ..)
  have full : M = (∫ x in (0:ℝ)..b,g x^2) + (g b)^2/(2*h) := by
    dsimp only [M]
    rw [← Ioc_union_Ioi_eq_Ioi hb.le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i1 i2,
      intervalIntegral.integral_of_le hb.le]
    have h1 : (∫ x in Ioc 0 b,u x^2)=(∫ x in Ioc 0 b,g x^2) := setIntegral_congr_fun measurableSet_Ioc (fun x hx => by rw [inside x hx])
    rw [h1,add_right_inj]
    rw [setIntegral_congr_fun measurableSet_Ioi (f:=fun x => u x^2) (g:=fun x => A*Real.exp (-(2*h)*x))
      (fun x hx => outside x hx.le),integral_const_mul,integral_exp_mul_Ioi hneg b]
    dsimp [A]
    rw [neg_mul,Real.exp_neg]
    field_simp [hh.ne']
  refine ⟨N,hN,rfl,?_,full⟩
  refine ⟨continuous_const.mul cu,continuous_const.mul cv,by rw [hu0,mul_zero],
    (fun x hx => mul_pos hN (hup x hx)),(fun x hx => (du x hx).const_mul N),
    (fun x hx => ((dv x hx).const_mul N).congr_deriv (by ring)),
    hscale ▸ Iu.const_mul (N^2),?_,?_⟩
  · rw [hscale,integral_const_mul]
    change N^2*M=1
    dsimp [N]; rw [inv_pow,Real.sq_sqrt hM.le,inv_mul_cancel₀ hM.ne']
  · exact fun f hC hcompact hs => ProfileCap.finite_profile_rayleigh_core hWF
      cu.continuousOn cv.continuousOn hup du dv hC hcompact hs

end ABCFormal.ProfilePoleCap
