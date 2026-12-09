import ABCFormal.ProfileCapGreen
import ABCFormal.ProfileCapSource
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Holomorphy of the complete cap transform at finite energies. A uniform
ODE bound and dominated convergence remove the apparent singularity at
the cap eigenvalue in the divided-difference formula. -/
noncomputable section
namespace ABCFormal.ProfileCapGreen
open Complex Set Filter MeasureTheory ProfileTransfer ProfileBasis ProfileCap
open scoped Topology Interval

private theorem energy_bound {V : ℝ→ℝ} (u : Column V) {b M R : ℝ} (hM : ∀ x∈Icc 0 b, |V x|≤M)
    (hu : ∀ z, u.y z 0=0 ∧ u.v z 0=1) {z : ℂ} (hz : ‖z‖≤R) {x : ℝ} (hx : x∈Icc 0 b) :
    ‖u.y z x‖ ≤ Real.exp (max 1 (M+R)*b) := by
  let Y := fun t => (u.y z t,u.v z t)
  let A := fun t => ((V t:ℂ)-z)
  let Y' := fun t => (u.v z t,A t*u.y z t)
  let K := max 1 (M+R)
  have hK : 1≤K := le_max_left .. 
  have hk : 0≤K := zero_le_one.trans hK
  have hc : Continuous Y := (u.cy _).prodMk (u.cv _)
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le (δ:=1) (ε:=0) (K:=K)
    hc.continuousOn (fun t _ => (u.dy z t).prodMk (u.dv z t))
    (by simp [Y,(hu z).1,(hu z).2,Prod.norm_def]) (fun t ht => by
      change ‖Y' t‖≤K*‖Y t‖+0
      rw [add_zero,Prod.norm_def]
      apply max_le
      · exact (norm_snd_le (Y t)).trans (le_mul_of_one_le_left (norm_nonneg _) hK)
      · change ‖A t*u.y z t‖ ≤ _
        rw [norm_mul]
        have ha : ‖A t‖≤K := (norm_sub_le _ _).trans (by
          rw [Complex.norm_real,Real.norm_eq_abs];exact (add_le_add (hM t (Ico_subset_Icc_self ht)) hz).trans (le_max_right ..))
        exact mul_le_mul ha (norm_fst_le (Y t)) (norm_nonneg _) hk) x hx
  rw [gronwallBound_ε0,one_mul,sub_zero] at hh
  exact (norm_fst_le (Y x)).trans (hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hk)))

private theorem interior_cont {V : ℝ→ℝ} (u : Column V) {b M : ℝ} (hb : 0≤b)
    (hM : ∀ x∈Icc 0 b, |V x|≤M) (hu : ∀ z,u.y z 0=0 ∧ u.v z 0=1) (e z : ℂ) :
    ContinuousAt (fun w => ∫ t in (0:ℝ)..b, u.y w t*u.y e t) z := by
  let R := ‖z‖+1
  let K := Real.exp (max 1 (M+R)*b)
  have hR : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖≤R := continuous_norm.continuousAt.eventually_le_const (by dsimp [R];linarith)
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=𝓝 z)
    (fun t => K*‖u.y e t‖) (Eventually.of_forall fun w => ((u.cy w).mul (u.cy e)).aestronglyMeasurable)
    (hR.mono fun w hw => ae_of_all _ fun t ht => by
      rw [uIoc_of_le hb] at ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (energy_bound u hM hu hw (Ioc_subset_Icc_self ht)) (norm_nonneg _))
    ((continuous_const.mul (u.cy e).norm).intervalIntegrable _ _)
    (ae_of_all _ fun t _ => ((u.ay t z).continuousAt.mul continuousAt_const).tendsto)

/-- Holomorphic on the physical pole-free cap-transform domain h²+z≠0,
including the point z=e. -/
theorem analytic_overlap {V : ℝ→ℝ} (u : Column V) {b M : ℝ} (hb : 0≤b)
    (hM : ∀ x∈Icc 0 b, |V x|≤M) (hu : ∀ z,u.y z 0=0 ∧ u.v z 0=1)
    {e z : ℂ} {h : ℝ}
    (hRobin : u.v e b= -(h:ℂ)*u.y e b) (hn : (h:ℂ)^2+z≠0) :
    AnalyticAt ℂ (fun w => sourceOverlap u b w e h) z := by
  have formula {w : ℂ} (hw : (h:ℂ)^2+w≠0) (hwe : e ≠ w) :
      sourceOverlap u b w e h=((h:ℂ)^2+e)*u.y e b*((h:ℂ)*u.y w b+u.v w b) /
        ((e-w)*((h:ℂ)^2+w)) := by
    have H : CommonModes b (fun t => (V t:ℂ)) w e (u.y w) (u.v w) (u.y e) (u.v e) :=
      ⟨(u.cy _).continuousOn,(u.cv _).continuousOn,(u.cy _).continuousOn,(u.cv _).continuousOn,
       fun t _ => ⟨(u.dy _ t).mono Ioi_subset_Ici_self,(u.dv _ t).mono Ioi_subset_Ici_self⟩,
       fun t _ => ⟨(u.dy _ t).mono Ioi_subset_Ici_self,(u.dv _ t).mono Ioi_subset_Ici_self⟩,
       (hu _).1,(hu _).1⟩
    apply (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hwe) hw)).mpr
    rw [mul_comm]
    exact full_pairing hb H hRobin hw
  have ordinary {w : ℂ} (hw : (h:ℂ)^2+w≠0) (hwe : e ≠ w) :
      AnalyticAt ℂ (fun w => sourceOverlap u b w e h) w := by
    apply (show AnalyticAt ℂ (fun t : ℂ => ((h:ℂ)^2+e)*u.y e b*((h:ℂ)*u.y t b+u.v t b)/
      ((e-t)*((h:ℂ)^2+t))) w from
      (analyticAt_const.mul ((analyticAt_const.mul (u.ay b w)).add (u.av b w))).div
        ((analyticAt_const.sub analyticAt_id).mul (analyticAt_const.add analyticAt_id))
        (mul_ne_zero (sub_ne_zero.mpr hwe) hw)).congr
    filter_upwards [(continuousAt_const.add continuousAt_id).eventually_ne hw,
      eventually_ne_nhds hwe.symm] with t ht he
    exact (formula ht he.symm).symm
  by_cases hwe : e=z
  · subst z
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [((continuousAt_const.add continuousAt_id).eventually_ne hn).filter_mono
        nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hwe
      exact (ordinary hw (Ne.symm hwe)).differentiableAt
    · apply (interior_cont u hb hM hu e e).add
      exact (continuousAt_const.mul ((continuousAt_const.mul (u.ay b e).continuousAt).add
        (u.av b e).continuousAt)).div (continuousAt_const.add continuousAt_id) hn
  · exact ordinary hn hwe

end ABCFormal.ProfileCapGreen

namespace ABCFormal.ProfileModel.Barrier
open Complex Set ProfileWall ProfileCap ProfileCapGreen ProfileTransfer
open scoped Topology

theorem cap_source_analytic (B : Barrier) (q : ℝ) {e : ℂ} {h : ℝ}
    (hR : (B.regular q).v e (B.a+B.d) = -(h:ℂ)*(B.regular q).y e (B.a+B.d))
    {z : ℂ} (hn : (h:ℂ)^2+z≠0) :
    AnalyticAt ℂ (fun z => sourceOverlap (B.regular q) (B.a+B.d) z e h) z := by
  obtain ⟨M,hM⟩ := B.bounded
  apply analytic_overlap (B.regular q) (M:=max 0 (q^2*M)) (add_pos B.well_pos B.width_pos).le _
    (regular_wall B.finite B.well_pos q) hR hn
  intro x hx
  by_cases hi : B.a≤x
  · have ht : x-B.a∈Icc 0 B.d := ⟨sub_nonneg.mpr hi,by linarith [hx.2]⟩
    simp only [potential,ite_eq_left hi,abs_of_nonneg (mul_nonneg (sq_nonneg q) (B.nonneg _ ht))]
    exact (mul_le_mul_of_nonneg_left (hM _ ht) (sq_nonneg q)).trans (le_max_right ..)
  · simp [potential,hi]

end ABCFormal.ProfileModel.Barrier
