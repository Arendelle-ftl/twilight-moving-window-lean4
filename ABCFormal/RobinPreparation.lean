import ABCFormal.RealShooting
import ABCFormal.PoschlCapOverlap
/-! Global normalization of the nodeless shooting solution. The two derivative
matching conditions follow from solving the continuous capped-potential ODE
on the whole line. The kinetic and potential estimates follow from the
integrated exact eigenvalue identity. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Real MeasureTheory Filter
open scoped Topology Interval
open ABCFormal.PoschlTeller

private theorem constant_right {g : ℝ→ℝ} {B x : ℝ} (hx : B≤x)
    (h : ∀ y, B≤y → HasDerivAt g 0 y) : g x=g B := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=B) (b:=x)
    (fun y (hy : y∈uIcc B x) => h y ((uIcc_of_le hx ▸ hy).1)) (intervalIntegrable_const (μ:=volume))
  simpa using (sub_eq_zero.mp ((show (0:ℝ)=_ by simpa using hi).symm))

private theorem robin_exterior {u v : ℝ→ℝ} {B m : ℝ}
    (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, B≤x → HasDerivAt v (m^2*u x) x) (hr : v B= -m*u B)
    (x : ℝ) (hx : B≤x) :
    u x=(u B*exp (m*B))*exp (-m*x) ∧ v x= -m*u x := by
  have H (y : ℝ) (hy : B≤y) : v y= -m*u y := by
    have eq := constant_right (g:=fun z => (v z+m*u z)*exp (-m*z)) hy (fun t ht =>
      (((hv t ht).add ((hu t).const_mul m)).mul (((hasDerivAt_id t).const_mul (-m)).exp)).congr_deriv
        (by simp only [Pi.add_apply,id_eq]; ring))
    rw [hr] at eq
    have hz : (v y+m*u y)*exp (-m*y)=0 := by simpa only [neg_mul,neg_add_cancel,zero_mul] using eq
    have := (mul_eq_zero.mp hz).resolve_right (exp_pos _).ne'
    linarith
  have h := constant_right (g:=fun z => u z*exp (m*z)) hx (fun t ht =>
    ((hu t).mul (((hasDerivAt_id t).const_mul m).exp)).congr_deriv (by rw [H t ht]; ring))
  refine ⟨?_, H x hx⟩
  change u x*exp (m*x)=u B*exp (m*B) at h
  rw [← h,neg_mul,Real.exp_neg]
  field_simp

private theorem exp_tail_integrable {g : ℝ→ℝ} {m B A : ℝ} (hm : 0<m) (hB : 0≤B)
    (hc : Continuous g) (ht : ∀ x, B≤x → g x=A*exp (-(2*m)*x)) :
    IntegrableOn g (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hB, integrableOn_union]
  exact ⟨(hc.intervalIntegrable 0 B).1,
    ((integrableOn_exp_mul_Ioi (a:= -(2*m)) (by linarith) B).const_mul A).congr
      ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun x hx => (ht x hx.le).symm)⟩

set_option maxHeartbeats 800000 in
/-- A positive Robin solution is a genuine normalizable eigenstate of the
crest-capped potential and its full quadratic-form expectation equals its
eigenvalue. -/
theorem normalized_capped_of_robin {q B eig E : ℝ} {u v : ℝ→ℝ}
    (hB : 0<B) (he : 0<eig) (heE : eig≤E) (heq : eig<q^2)
    (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, HasDerivAt v ((cappedPotential q B x-eig)*u x) x)
    (hw : u 0=0) (hp : ∀ x∈Ioc 0 B, 0<u x)
    (hr : v B= -sqrt (q^2-eig)*u B) :
    ∃ N : ℝ, 0<N ∧ CappedPreparation q B eig E (fun x => N*u x) (fun x => N*v x) ∧
      (∫ x in Ioi (0:ℝ), (N*v x)^2)+(∫ x in Ioi (0:ℝ), cappedPotential q B x*(N*u x)^2)=eig := by
  let V := cappedPotential q B
  let m := sqrt (q^2-eig)
  have hm : 0<m := Real.sqrt_pos.mpr (sub_pos.mpr heq)
  have hm2 : m^2=q^2-eig := Real.sq_sqrt (sub_nonneg.mpr heq.le)
  have hV := cappedPotential_continuous q B
  have Vpos (x : ℝ) : 0≤V x := sq_nonneg _
  have Vout (x : ℝ) (hx : B≤x) : V x=q^2 := by simp [V,cappedPotential,potential,min_eq_right hx]
  have tail := robin_exterior (m:=m) hu (fun x hx => by simpa only [hm2,← Vout x hx] using hv x) hr
  let A := u B*exp (m*B)
  have t1 (x : ℝ) (hx : B≤x) : u x^2=A^2*exp (-(2*m)*x) := by
    rw [(tail x hx).1,mul_pow,← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  have CU := continuous_iff_continuousAt.mpr (fun x => (hu x).continuousAt)
  have CV := continuous_iff_continuousAt.mpr (fun x => (hv x).continuousAt)
  have Iu : IntegrableOn (fun x => u x^2) (Ioi 0) := exp_tail_integrable hm hB.le (CU.pow 2) t1
  have Iv : IntegrableOn (fun x => v x^2) (Ioi 0) :=
    exp_tail_integrable (g := fun x => v x^2) (A:=(-m)^2*A^2) hm hB.le (CV.pow 2)
      (fun x hx => by rw [(tail x hx).2,mul_pow,t1 x hx]; ring)
  have Ip := exp_tail_integrable (A:=q^2*A^2) hm hB.le (hV.mul (CU.pow 2))
    (fun x hx => by change V x*u x^2=_; rw [Vout x hx,t1 x hx]; ring)
  have hpos (x : ℝ) (hx : 0<x) : 0<u x := by
    rcases le_total x B with h|h
    · exact hp x ⟨hx,h⟩
    rw [(tail x h).1]
    exact mul_pos (mul_pos (hp B ⟨hB,le_rfl⟩) (exp_pos _)) (exp_pos _)
  let M := ∫ x in Ioi (0:ℝ),u x^2
  have hM : 0<M := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun x => sq_nonneg (u x))) Iu).2
    exact ((Measure.measure_Ioo_pos volume).mpr hB).trans_le (measure_mono (fun x (hx : x∈Ioo 0 B) =>
      show x∈Function.support (fun y => u y^2) ∩ Ioi 0 from ⟨pow_ne_zero 2 (hpos x hx.1).ne',hx.1⟩))
  have h0 := Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hm) tendsto_id)
  have topU : Tendsto u atTop (𝓝 0) := by
    apply (show Tendsto (fun x : ℝ => A*exp (-m*x)) atTop (𝓝 0) by simpa using h0.const_mul A).congr'
    exact (eventually_ge_atTop B).mono fun x hx => (tail x hx).1.symm
  have topV : Tendsto v atTop (𝓝 0) := by
    apply (show Tendsto (fun x => -m*u x) atTop (𝓝 0) by simpa using topU.const_mul (-m)).congr'
    exact (eventually_ge_atTop B).mono fun x hx => (tail x hx).2.symm
  have iden : (∫ x in Ioi (0:ℝ),v x^2)+(∫ x in Ioi (0:ℝ),V x*u x^2)=eig*M := by
    have top : Tendsto (fun x => u x*v x) atTop (𝓝 0) := by simpa using topU.mul topV
    have eq := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (fun x _ =>
      ((hu x).mul (hv x)).congr_deriv (show _ = v x^2+V x*u x^2-eig*u x^2 by dsimp [V]; ring))
      ((Iv.add Ip).sub (Iu.const_mul eig)) top
    have Iuv : IntegrableOn (fun x => v x^2+V x*u x^2) (Ioi 0) := Iv.add Ip
    have ie : IntegrableOn (fun x => eig*u x^2) (Ioi 0) := Iu.const_mul eig
    rw [integral_sub Iuv ie] at eq
    simp only [Pi.mul_apply] at eq
    have Is : IntegrableOn (fun x => V x*u x^2) (Ioi 0) := Ip
    rw [integral_add Iv Is,integral_const_mul,hw,zero_mul,sub_zero] at eq
    exact sub_eq_zero.mp eq
  let N := (sqrt M)⁻¹
  have hN : 0<N := inv_pos.mpr (Real.sqrt_pos.mpr hM)
  have hNM : N^2*M=1 := by dsimp [N]; rw [inv_pow,Real.sq_sqrt hM.le,inv_mul_cancel₀ hM.ne']
  have mass : (fun x => (N*u x)^2) = fun x => N^2*u x^2 := by funext; ring
  have kin : (fun x => (N*v x)^2) = fun x => N^2*v x^2 := by funext; ring
  have pot : (fun x => V x*(N*u x)^2) = fun x => N^2*(V x*u x^2) := by funext; ring
  have energy : (∫ x in Ioi (0:ℝ), (N*v x)^2)+(∫ x in Ioi (0:ℝ),V x*(N*u x)^2)=eig := by
    rw [kin,pot,integral_const_mul,integral_const_mul,← mul_add,iden,mul_left_comm, hNM,mul_one]
  refine ⟨N,hN,?_,energy⟩
  have pk : 0≤∫ x in Ioi (0:ℝ), (N*v x)^2 := integral_nonneg fun x => sq_nonneg _
  have pp : 0≤∫ x in Ioi (0:ℝ),V x*(N*u x)^2 := integral_nonneg fun x => mul_nonneg (Vpos x) (sq_nonneg _)
  have kbound := (le_add_of_nonneg_right (a:=(∫ x in Ioi (0:ℝ), (N*v x)^2)) pp).trans (energy.le.trans heE)
  have pbound := (le_add_of_nonneg_left (a:=(∫ x in Ioi (0:ℝ),V x*(N*u x)^2)) pk).trans (energy.le.trans heE)
  have hImass : IntegrableOn (fun x => (N*u x)^2) (Ioi 0) := mass.symm ▸ Iu.const_mul (N^2)
  have hIkin : IntegrableOn (fun x => (N*v x)^2) (Ioi 0) := kin.symm ▸ Iv.const_mul (N^2)
  have hIpot : IntegrableOn (fun x => V x*(N*u x)^2) (Ioi 0) := pot.symm ▸ Ip.const_mul (N^2)
  have hmass : (∫ x in Ioi (0:ℝ), (N*u x)^2)=1 := by rw [mass,integral_const_mul]; exact hNM
  exact {
    cont := continuous_const.mul CU
    dcont := continuous_const.mul CV
    deriv := fun x _ => (hu x).const_mul N
    wall := by rw [hw,mul_zero]
    nonneg := fun x hx => mul_nonneg hN.le (hx.eq_or_lt.elim (fun e => by rw [← e,hw]) (fun e => (hpos x e).le))
    mass_int := hImass
    normalized := hmass
    kin_int := hIkin
    kinetic := kbound
    pot_int := hIpot
    pot_nonneg := fun x _ => Vpos x
    potential := pbound
    eigen_pos := he
    eigen_le := heE
    equation := fun x _ => ((hv x).const_mul N).congr_deriv (by ring) }

end ABCFormal.PoschlSeries
