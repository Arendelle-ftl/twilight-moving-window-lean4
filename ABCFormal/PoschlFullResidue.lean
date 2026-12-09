import ABCFormal.PoschlCoupling
import ABCFormal.PoschlResidue
import ABCFormal.PoschlComparison

/-! The residue of the physical projected Green function for the entire
capped eigenfunction. Dominated convergence interchanges the full, improper
source integral with extraction of the simple energy pole. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries
open ABCFormal.PoschlTeller

theorem full_projected_source_residue {q c : ℝ} (hq : 1 ≤ q)
    {p : ℂ} (hp : ‖p‖ < 1/2) (hp0 : p ≠ 0) {x : ℝ} (hx : 0 ≤ x) {ψ : ℝ → ℝ}
    (hψc : Continuous ψ) (hψ : ∀ y, 0 ≤ y → 0 ≤ ψ y)
    (hi : IntegrableOn (fun y => exp y*ψ y) (Ioi 0))
    (hz : rightJost (q^2) (log (c*q)) p 0 = 0) (hd : deriv (wallValue q c) p ≠ 0) :
    Tendsto (fun k : ℂ => (p^2-k^2)*(∫ y in Ioi (0:ℝ),
      pairGreen (q^2) (log (c*q)) k x y*(ψ y:ℂ))) (𝓝[≠] p)
      (𝓝 (poleFactor (q^2) (log (c*q)) p * pairRegular (q^2) (log (c*q)) p x *
        fullPoleCoupling q c p ψ)) := by
  let B := log (c*q)
  let N := fun (k : ℂ) (y : ℝ) =>
    pairRegular (q^2) B k (min x y)*rightJost (q^2) B k (max x y)*(ψ y:ℂ)
  have hq0 : 0 < q := by linarith
  have hnb := (continuous_norm.continuousAt (x:=p)).eventually_lt_const hp
  have hdisk := hnb.and ((continuousAt_id (x:=p)).eventually_ne hp0)
  have cspace (k : ℂ) (hk : ‖k‖≤1/2) (hk0 : k ≠ 0) : Continuous (N k) := by
    obtain ⟨_,_,_,hs⟩ := pairRegular_spatial_IVP (sq_nonneg q) hk hk0 B
    have hu := continuous_iff_continuousAt.mpr (fun z => (hs z).1.continuousAt)
    have hf := continuous_iff_continuousAt.mpr (fun z => (rightJost_hasDerivAt (sq_nonneg q) hk B z).continuousAt)
    exact ((hu.comp (continuous_const.min continuous_id)).mul (hf.comp (continuous_const.max continuous_id))).mul
      (Complex.continuous_ofReal.comp hψc)
  let Z := (1+2*q^2)*exp (π*q)*(1+exp (2*B))
  obtain ⟨v,hs⟩ := regularValue_zero_real_IVP (sq_pos_of_pos hq0) B
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 x) (hs.u_cont.mono Icc_subset_Ici_self)
  have hM0 := (norm_nonneg _).trans (hM 0 ⟨le_rfl,hx⟩)
  let C := (exp x*M)*Z*exp x
  have hbound (k : ℂ) (hk : ‖k‖ ≤ 1/2) (hk0 : k ≠ 0) (y : ℝ) (hy : 0 ≤ y) :
      ‖N k y‖ ≤ C*(exp y*ψ y) := by
    have hl : min x y ∈ Icc 0 x := ⟨le_min hx hy,min_le_left ..⟩
    have hb := pairRegular_modulus_le hq0 hk hk0 hk B hl.1
    have hr : ‖pairRegular (q^2) B k (min x y)‖ ≤ exp x*M := by
      apply hb.trans
      apply mul_le_mul _ ((le_abs_self _).trans (hM _ hl)) (hl.1.trans (hs.lower_bounds
        (fun z _ => by positivity) _ hl.1).1) (exp_pos _).le
      exact exp_le_exp.mpr (by linarith [hl.2])
    have him : -k.im ≤ 1 := (neg_le_abs _).trans ((Complex.abs_im_le_norm k).trans (hk.trans (by norm_num)))
    have ht : 0 ≤ max x y := hx.trans (le_max_left ..)
    have hph : ‖Complex.exp (Complex.I*k*(max x y:ℝ))‖ ≤ exp x*exp y := by
      rw [← exp_add,Complex.norm_exp]
      apply exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,one_mul,mul_zero,sub_zero,zero_sub]
      apply (mul_le_of_le_one_left ht him).trans
      exact max_le (by linarith) (by linarith)
    have hf : ‖rightJost (q^2) B k (max x y)‖ ≤ (exp x*exp y)*Z := by
      rw [rightJost,norm_mul]
      exact mul_le_mul hph (profile_mass_bound hq ht hk) (norm_nonneg _) (by positivity)
    dsimp only [N]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hψ y hy)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul hr hf (norm_nonneg _) (by positivity)) (hψ y hy)).trans_eq
    dsimp [C]
    ring
  have hN : ContinuousAt (fun k : ℂ => ∫ y in Ioi (0:ℝ), N k y) p := by
    refine continuousAt_of_dominated (μ:=volume.restrict (Ioi (0:ℝ))) (bound:=fun y => C*(exp y*ψ y))
      (hdisk.mono (fun k hk => (cspace k hk.1.le hk.2).aestronglyMeasurable)) ?_ (hi.const_mul C) ?_
    · filter_upwards [hdisk] with k hk
      exact (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun y hy => hbound k hk.1.le hk.2 y hy.le
    · exact Eventually.of_forall (fun y => ((pairRegular_continuousAt (sq_nonneg q) hp hp0 B (min x y)).mul
        (rightJost_analytic_at (sq_nonneg q) B (max x y) hp).continuousAt).mul continuousAt_const)
  have H := residue_numerator (sq_nonneg q) hp B hz hd hN
  have hf (k : ℂ) : (∫ y in Ioi (0:ℝ),pairGreen (q^2) B k x y*(ψ y:ℂ)) =
      (∫ y in Ioi (0:ℝ),N k y)/rightJost (q^2) B k 0 := by
    rw [←integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    unfold pairGreen N
    ring
  have hNp (y : ℝ) : N p y =
      (rightJostSlope (q^2) B p 0*pairRegular (q^2) B p x)*(pairRegular (q^2) B p y*(ψ y:ℂ)) := by
    unfold N
    rw [pairRegular_at_pole (sq_nonneg q) hp.le hp0 B hz]
    rcases le_total x y with hh|hh
    · rw [min_eq_left hh,max_eq_right hh]; ring
    · rw [min_eq_right hh,max_eq_left hh]; ring
  have hN' : (∫ y in Ioi (0:ℝ),N p y) = (rightJostSlope (q^2) B p 0*pairRegular (q^2) B p x)*fullPoleCoupling q c p ψ := by simp only [hNp,integral_const_mul,fullPoleCoupling];rfl
  rw [hN'] at H
  have heq : -(2*p)*((rightJostSlope (q^2) B p 0*pairRegular (q^2) B p x)*fullPoleCoupling q c p ψ)/
        deriv (fun k => rightJost (q^2) B k 0) p =
      poleFactor (q^2) B p*pairRegular (q^2) B p x*fullPoleCoupling q c p ψ := by unfold poleFactor;ring
  rw [heq] at H
  exact H.congr (fun k => by rw [hf])

end ABCFormal.PoschlSeries
