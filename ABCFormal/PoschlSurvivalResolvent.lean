import ABCFormal.PoschlSurvival
import Mathlib.MeasureTheory.Integral.Prod

/-! The pole coefficient of the survival amplitude is the residue of the
doubly projected resolvent, with absolute domination on the full quadrant. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace ABCFormal.PoschlSeries

def survivalResolvent (q B : ℝ) (k : ℂ) (ψ : ℝ → ℝ) : ℂ :=
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  ∫ z : ℝ × ℝ, (ψ z.1:ℂ)*pairGreen (q^2) B k z.1 z.2*(ψ z.2:ℂ) ∂μ.prod μ

/-- Almost every pair for the product of the positive half-line measures lies in the positive quadrant. -/
theorem ae_positive_quadrant :
    ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))),
      0 < z.1 ∧ 0 < z.2 := by
  have hquad : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := by
    change MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
    exact measurableSet_Ioi.prod measurableSet_Ioi
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => 0 < z.1 ∧ 0 < z.2) hquad).mpr
  have hpos : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < x := ae_restrict_mem measurableSet_Ioi
  filter_upwards [hpos] with x hx
  exact hpos.mono fun y hy => ⟨hx, hy⟩

private theorem rightJost_global_bound {q B : ℝ} (hq : 1 ≤ q) {k : ℂ} (hk : ‖k‖ ≤ 1/2)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖rightJost (q^2) B k x‖ ≤ ((1+2*q^2)*exp (π*q)*(1+exp (2*B)))*exp x := by
  have him : -k.im ≤ 1 := (neg_le_abs _).trans ((Complex.abs_im_le_norm k).trans (hk.trans (by norm_num)))
  have hex : ‖Complex.exp (Complex.I*k*x)‖ ≤ exp x := by
    rw [Complex.norm_exp,exp_le_exp]
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,mul_zero,sub_zero,zero_sub]
    exact mul_le_of_le_one_left hx him
  rw [rightJost,norm_mul,mul_comm _ (exp x)]
  exact mul_le_mul hex (profile_mass_bound hq hx hk) (norm_nonneg _) (exp_pos _).le

set_option maxHeartbeats 1600000 in
theorem survival_resolvent_residue {q c : ℝ} (hq : 1 ≤ q) {p : ℂ} (hp : ‖p‖<1/2) (hp0 : p ≠ 0)
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψ : ∀ x, 0≤x → 0≤ψ x)
    (hi : IntegrableOn (fun x => exp x*ψ x) (Ioi 0))
    (hz : rightJost (q^2) (log (c*q)) p 0 = 0) (hd : deriv (wallValue q c) p ≠ 0) :
    Tendsto (fun k : ℂ => (p^2-k^2)*survivalResolvent q (log (c*q)) k ψ) (𝓝[≠] p)
      (𝓝 (survivalPole q c p ψ)) := by
  let B := log (c*q)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let Z := (1+2*q^2)*exp (π*q)*(1+exp (2*B))
  let A := 2*Z^2/‖p‖
  let N := fun (k : ℂ) (z : ℝ × ℝ) =>
    (ψ z.1:ℂ)*pairRegular (q^2) B k (min z.1 z.2)*rightJost (q^2) B k (max z.1 z.2)*(ψ z.2:ℂ)
  let w := fun x : ℝ => exp x*ψ x
  have hZ : 0≤Z := by dsimp [Z]; positivity
  have hn : 0<‖p‖ := norm_pos_iff.mpr hp0
  have hA : 0≤A := by dsimp [A]; positivity
  have hdisk : ∀ᶠ k : ℂ in 𝓝 p, ‖k‖<1/2 ∧ ‖p‖/2<‖k‖ :=
    ((continuous_norm.continuousAt (x:=p)).eventually_lt_const hp).and
      ((continuous_norm.continuousAt (x:=p)).eventually_const_lt (by linarith))
  have hspace (k : ℂ) (hk : ‖k‖≤1/2) (hk0 : k ≠ 0) : Continuous (N k) := by
    obtain ⟨_,_,_,hs⟩ := pairRegular_spatial_IVP (sq_nonneg q) hk hk0 B
    have hu := continuous_iff_continuousAt.mpr (fun z => (hs z).1.continuousAt)
    have hf := continuous_iff_continuousAt.mpr (fun z => (rightJost_hasDerivAt (sq_nonneg q) hk B z).continuousAt)
    exact ((((Complex.continuous_ofReal.comp hψc).comp continuous_fst).mul
      (hu.comp (continuous_fst.min continuous_snd))).mul (hf.comp (continuous_fst.max continuous_snd))).mul
      ((Complex.continuous_ofReal.comp hψc).comp continuous_snd)
  have hr (k : ℂ) (hk : ‖k‖≤1/2) (hl : ‖p‖/2<‖k‖) (x : ℝ) (hx : 0≤x) :
      ‖pairRegular (q^2) B k x‖ ≤ A*exp x := by
    have hb (k : ℂ) (hk : ‖k‖≤1/2) : ‖rightJost (q^2) B k 0‖≤Z := by
      simpa only [exp_zero,mul_one] using (rightJost_global_bound (B:=B) hq hk (le_refl (0:ℝ)))
    have hkn : ‖-k‖≤1/2 := by simpa using hk
    have hterm k₁ k₂ (h1 : ‖k₁‖≤1/2) (h2 : ‖k₂‖≤1/2) :
        ‖rightJost (q^2) B k₁ 0*rightJost (q^2) B k₂ x‖ ≤ Z*(Z*exp x) := by
      rw [norm_mul]
      exact mul_le_mul (hb _ h1) (rightJost_global_bound hq h2 hx) (norm_nonneg _) hZ
    rw [pairRegular,norm_div,norm_mul,norm_mul,Complex.norm_I,mul_one]
    norm_num only [Complex.norm_ofNat]
    refine (div_le_div_of_nonneg_right ((norm_sub_le ..).trans (add_le_add (hterm _ _ hkn hk) (hterm _ _ hk hkn))) (by positivity)).trans ?_
    apply (div_le_div_of_nonneg_left (by positivity) hn (by linarith)).trans_eq
    dsimp [A]
    ring
  have hae : ∀ᵐ z : ℝ×ℝ ∂μ.prod μ, 0<z.1 ∧ 0<z.2 := ae_positive_quadrant
  have hb (k : ℂ) (hk : ‖k‖≤1/2) (hl : ‖p‖/2<‖k‖) : ∀ᵐ z : ℝ×ℝ ∂μ.prod μ, ‖N k z‖ ≤ (A*Z)*(w z.1*w z.2) := by
    filter_upwards [hae] with z ⟨hx,hy⟩
    have h1 := hr k hk hl _ (le_min hx.le hy.le)
    have h2 := rightJost_global_bound (B:=B) hq hk (hx.le.trans (le_max_left z.1 z.2))
    dsimp only [N]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hψ _ hx.le),abs_of_nonneg (hψ _ hy.le)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1 (hψ _ hx.le)) h2 (norm_nonneg _)
      (mul_nonneg (hψ _ hx.le) (mul_nonneg hA (exp_pos _).le))) (hψ _ hy.le)).trans_eq
    dsimp only [w]
    have he : exp (min z.1 z.2)*exp (max z.1 z.2) = exp z.1*exp z.2 := by
      rw [←exp_add,←exp_add,min_add_max]
    linear_combination (A*Z*ψ z.1*ψ z.2)*he
  have hN : ContinuousAt (fun k : ℂ => ∫ z : ℝ×ℝ, N k z ∂μ.prod μ) p := by
    refine continuousAt_of_dominated (μ:=μ.prod μ) (bound:=fun z : ℝ×ℝ => (A*Z)*(w z.1*w z.2)) ?_
      (hdisk.mono fun k h => hb k h.1.le h.2) ((hi.mul_prod hi).const_mul _) ?_
    · filter_upwards [hdisk] with k ⟨hk,hk'⟩
      exact (hspace k hk.le (norm_pos_iff.mp (by linarith))).aestronglyMeasurable
    · apply Eventually.of_forall
      intro z
      have h₁ := pairRegular_continuousAt (sq_nonneg q) hp hp0 B (min z.1 z.2)
      have h₂ := (rightJost_analytic_at (sq_nonneg q) B (max z.1 z.2) hp).continuousAt
      exact (((continuousAt_const.mul h₁).mul h₂).mul continuousAt_const)
  have H := residue_numerator (sq_nonneg q) hp B hz hd hN
  have hN' (z : ℝ×ℝ) : N p z = rightJostSlope (q^2) B p 0*
      ((pairRegular (q^2) B p z.1*(ψ z.1:ℂ))*(pairRegular (q^2) B p z.2*(ψ z.2:ℂ))) := by
    dsimp only [N]
    rw [pairRegular_at_pole (sq_nonneg q) hp.le hp0 B hz]
    rcases le_total z.1 z.2 with h|h
    · rw [min_eq_left h,max_eq_right h]; ring
    · rw [min_eq_right h,max_eq_left h]; ring
  have he : (∫ z : ℝ×ℝ, N p z ∂μ.prod μ) = rightJostSlope (q^2) B p 0*(fullPoleCoupling q c p ψ)^2 := by
    let r := fun x => pairRegular (q^2) B p x*(ψ x:ℂ)
    have hi' : (∫ z : ℝ×ℝ, r z.1*r z.2 ∂μ.prod μ) = (∫ x, r x ∂μ)*(∫ x, r x ∂μ) :=
      integral_prod_mul r r
    simp only [hN',integral_const_mul]
    change rightJostSlope (q^2) B p 0*(∫ z : ℝ×ℝ, r z.1*r z.2 ∂μ.prod μ) = _
    rw [hi',pow_two (fullPoleCoupling q c p ψ)];rfl
  rw [he] at H
  have heq : -(2*p)*(rightJostSlope (q^2) B p 0*(fullPoleCoupling q c p ψ)^2)/deriv (fun k => rightJost (q^2) B k 0) p = survivalPole q c p ψ := by
    rw [survivalPole_factor]; unfold poleFactor; dsimp [B]; ring
  rw [heq] at H
  apply H.congr
  intro k
  unfold survivalResolvent
  rw [←integral_div]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by dsimp [N,pairGreen,B];ring)

end ABCFormal.PoschlSeries
