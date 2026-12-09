import ABCFormal.ProfileRefined
import ABCFormal.ProfileCapResult

/-! Same open Hamiltonian, same pole, two preparations. The explicit
threshold integral for the box gives the same ratio 1/2 as the full cap.
Consequently their late-envelope times differ by o(1) even in lifetime
units; their individual leading terms are of order q. -/
noncomputable section
namespace ABCFormal.ProfileBox
open MeasureTheory Set Filter
open scoped Topology Interval

theorem boxed_first_moment {a : ℝ} (ha : 0<a) :
    overlap a 0 = ((2/scale a:ℝ):ℂ) := by
  let k := freq a
  have hk : k≠0 := (freq_pos ha).ne'
  have hp (x : ℝ) : HasDerivAt (fun y : ℝ => -y*Real.cos (k*y)/k + Real.sin (k*y)/k^2)
      (x*Real.sin (k*x)) x := by
    have h : HasDerivAt (fun y : ℝ => k*y) k x := by simpa using (hasDerivAt_id x).const_mul k
    apply (((((hasDerivAt_id x).fun_neg.fun_mul h.cos).div_const k)).fun_add (h.sin.div_const (k^2))).congr_deriv
    simp only [id_eq]
    field_simp [hk]; ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=a)
    (fun x _ => hp x) ((continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable ..)
  have hka : k*a=Real.pi := freq_mul ha
  simp only [hka,Real.cos_pi,Real.sin_pi,mul_zero,Real.sin_zero,Real.cos_zero,neg_zero,
    zero_mul,zero_div,mul_neg_one,neg_neg,add_zero,sub_zero] at hi
  have he (x : ℝ) : mode 0 x*(box a x:ℂ)=((Real.sqrt (2/a)*(x*Real.sin (k*x)):ℝ):ℂ) := by
    rw [mode_zero,← Complex.ofReal_mul]; congr 1; dsimp [box,k]; ring
  simp only [overlap,he,intervalIntegral.integral_ofReal,intervalIntegral.integral_const_mul,hi]
  congr 1
  change Real.sqrt (2/a)*(a/k)=2/(k*Real.sqrt (2/a))
  generalize hr : Real.sqrt (2/a)=r
  have hs : r^2=2/a := hr ▸ Real.sq_sqrt (by positivity)
  have hsn : 0<r := hr ▸ Real.sqrt_pos.mpr (by positivity)
  apply (eq_div_iff (mul_ne_zero hk hsn.ne')).mpr
  calc
    _ = a*r^2 := by field_simp [hk]
    _ = 2 := by rw [hs]; field_simp

theorem boxed_ratio {a : ℝ} (ha : 0<a) {P : ℝ→ℂ} (hP : Tendsto P atTop (𝓝 (freq a:ℂ))) :
    Tendsto (fun q => ‖overlap a (P q)‖/‖overlap a 0‖) atTop (𝓝 (1/2:ℝ)) := by
  have hh := ((continuous_overlap a).continuousAt.tendsto.comp hP).norm.div_const ‖overlap a 0‖
  have h := scale_pos ha
  rw [overlap_at_frequency ha,boxed_first_moment ha,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr h),abs_of_pos (div_pos (by norm_num) h),
    div_div_div_cancel_right₀ h.ne'] at hh
  simpa [boxed_first_moment ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,abs_of_pos (div_pos (by norm_num : 0<(2:ℝ)) h)] using hh

end ABCFormal.ProfileBox

namespace ABCFormal.ProfileModel
open Filter Set MeasureTheory ProfileBox ProfilePoleCap
open scoped Topology Interval
namespace Barrier
/-- Build a geometric barrier from raw shape hypotheses. Boundedness
on its compact support follows from the finite continuous partition. -/
def ofProfile (a d : ℝ) (U : ℝ→ℝ) (ha : 0<a) (hd : 0<d)
    (hj : ProfileTransfer.FiniteProfile U) (hu : ∀ x ∈ Icc 0 d, 0≤U x)
    (hm : ∀ s t : ℝ, 0≤s → s<t → t≤d → 0<∫ x in s..t, U x) : Barrier :=
  ⟨a,d,U,hj,ha,hd,hu,ProfileTerminal.upper_bound hj 0 d,hm⟩

def groundSource (B : Barrier) (vc : ℝ) (k : ℝ→ℝ) :=
  B.capSource (fun q => (k q)^2) (fun q => rootH vc q (k q))

/-- Both preparations use the very same outgoing pole. The last conclusion
identifies their finite shifts as well as their leading coefficients. -/
theorem common_twilight (B : Barrier) (vc : ℝ) (hvc : 0<vc) :
    ∃ P : ℝ→ℂ, ∃ k : ℝ→ℝ, B.GroundPole P ∧ B.CappedGround vc k ∧
    Tendsto (fun q => Real.log (1/Gamma P q)/B.action q) atTop (𝓝 2) ∧
    (∀ J ∈ ({B.boxedSource,B.groundSource vc k}:Set (ℝ→ℂ→ℂ)),
      Tendsto (fun q => Real.log (B.poleNorm P J q/B.tailNorm J q)/B.action q) atTop (𝓝 2) ∧
      Tendsto (fun q => B.twilight P J q/B.action q) atTop (𝓝 10) ∧
      Tendsto (fun q => B.twilight P J q/B.resonanceAction P q) atTop (𝓝 10) ∧
      Tendsto (fun q => B.twilight P J q-5*Real.log (1/Gamma P q)-
        3*Real.log (Real.log (1/Gamma P q))) atTop
        (𝓝 (2*Real.log (B.shiftRatio (1/2))+3*Real.log 5))) ∧
    Tendsto (fun q => B.twilight P (B.groundSource vc k) q-B.twilight P B.boxedSource q)
      atTop (𝓝 0) := by
  obtain ⟨P,k,hP,hk,hr,_,_,_⟩ := B.capped_twilight vc hvc
  have hb := boxed_ratio B.well_pos hP.near
  have hrc := B.source_refinement hP (B.groundSource vc k) (by norm_num : 0<(1/2:ℝ)) hr
  have hrb := B.source_refinement hP B.boxedSource (by norm_num : 0<(1/2:ℝ)) hb
  have hdiff := hrc.sub hrb
  rw [sub_self] at hdiff
  refine ⟨P,k,hP,hk,B.log_width hP,?_,hdiff.congr fun q => by ring⟩
  intro J hJ
  have hratio : Tendsto (fun q => ‖J q (P q)‖/‖J q 0‖) atTop (𝓝 (1/2:ℝ)) := by
    rcases hJ with rfl|hJ
    · exact hb
    · rw [Set.mem_singleton_iff.mp hJ]
      exact hr
  have hpos : 0<(1/2:ℝ) := by norm_num
  exact ⟨(B.source_log_costs hP J hpos hratio).1,(B.source_twilight hP J hpos hratio).2.1,
    (B.source_twilight hP J hpos hratio).2.2,B.source_refinement hP J hpos hratio⟩

end Barrier
end ABCFormal.ProfileModel
