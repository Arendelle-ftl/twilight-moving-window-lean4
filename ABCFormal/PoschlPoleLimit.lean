import ABCFormal.PoschlPoleInner
import ABCFormal.GlobalIVP
import Mathlib.Analysis.ODE.Gronwall

/-! In shifted-cavity scaling the Dirichlet-normalized pole profile and its
spatial derivative converge on every fixed interval to the Liouville IVP.
The estimates apply to arbitrary convergent low-momentum paths. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex MeasureTheory
open scoped Topology Interval

def cavityPotential (q c x : ℝ) := q^2/Real.cosh (x-Real.log (c*q))^2
def liouvillePotential (c x : ℝ) := 4*(Real.exp x/c)^2

private theorem cavity_formula {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (x : ℝ) :
    cavityPotential q c x = liouvillePotential c x / (1+((Real.exp x/c)/q)^2)^2 := by
  have hx := (Real.exp_pos x).ne'
  rw [cavityPotential,liouvillePotential,Real.cosh_eq,Real.exp_neg,Real.exp_sub,Real.exp_log (mul_pos hc hq)]
  field_simp [hc.ne',hq.ne',hx]
  ring

theorem cavityPotential_error {c q : ℝ} (hc : 0 < c) (hq : 0 < q) {x R : ℝ} (hx : x ≤ R) :
    ‖cavityPotential q c x-liouvillePotential c x‖ ≤ 8*(Real.exp R/c)^4/q^2 := by
  let a := Real.exp x/c
  let s := (a/q)^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have haR : a ≤ Real.exp R/c := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hx) hc.le
  have hs : 0 ≤ s := sq_nonneg _
  have hden : 0 < (1+s)^2 := by positivity
  have h1 : 1/(1+s)^2 ≤ 1 := (div_le_one hden).mpr (by nlinarith [sq_nonneg s])
  have h2 : 1-1/(1+s)^2 ≤ 2*s := by
    rw [sub_le_comm,le_div_iff₀ hden]
    nlinarith [sq_nonneg s,mul_nonneg (sq_nonneg s) hs]
  rw [cavity_formula hc hq,Real.norm_eq_abs]
  change |4*a^2/(1+s)^2-4*a^2| ≤ _
  rw [show 4*a^2/(1+s)^2-4*a^2 = -(4*a^2*(1-1/(1+s)^2)) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h1))]
  calc
    _ ≤ 4*a^2*(2*s) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 8*a^4/q^2 := by dsimp [s]; ring
    _ ≤ _ := by gcongr

/-- Cauchy data as the value and ordinary spatial derivative. -/
def cavityData (q c : ℝ) (p : ℂ) (x : ℝ) : ℂ × ℂ :=
  (pairRegular (q^2) (Real.log (c*q)) p x,deriv (pairRegular (q^2) (Real.log (c*q)) p) x)

theorem cavityData_liouville_limit {c p₀ : ℝ} (hc : 0 < c) (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2)
    {P : ℝ → ℂ} (hP : Tendsto P atTop (𝓝 (p₀:ℂ))) {u v : ℝ → ℝ}
    (hiv : ABCFormal.DirichletZeroSolution (fun x => liouvillePotential c x-p₀^2) u v)
    {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun q x => cavityData q c (P q) x)
      (fun x => ((u x:ℂ),(v x:ℂ))) atTop (Icc 0 R) := by
  let K := 1+(2*Real.exp R/c)^2
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [sq_nonneg (2*Real.exp R/c)]
  have hK0 := zero_lt_one.trans_le hK
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hiv.u_cont.mono (show Icc 0 R ⊆ Ici 0 from Icc_subset_Ici_self))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hR))
  let err := fun q : ℝ => 8*(Real.exp R/c)^4/q^2+‖P q^2-(p₀:ℂ)^2‖
  have hlim : Tendsto err atTop (𝓝 0) := by
    have hq : Tendsto (fun q : ℝ => q^2) atTop atTop := tendsto_pow_atTop (by decide)
    have he := (tendsto_const_nhds (x:=8*(Real.exp R/c)^4)).div_atTop hq
    have hp := ((hP.pow 2).sub_const ((p₀:ℂ)^2)).norm
    simpa only [sub_self,norm_zero,add_zero] using he.add hp
  let cap := fun q : ℝ => err q*M/K*(Real.exp (K*R)-1)
  have hcapLim : Tendsto cap atTop (𝓝 0) := by
    simpa only [zero_mul,zero_div] using ((hlim.mul_const M).div_const K).mul_const (Real.exp (K*R)-1)
  have hpn : ‖(p₀:ℂ)‖ < 1/2 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀] using hp₁
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hP.norm.eventually_le_const hpn,hP.eventually_ne (Complex.ofReal_ne_zero.mpr hp₀.ne'),
    eventually_gt_atTop (0:ℝ),hcapLim.eventually (Iio_mem_nhds hε)] with q hp hpz hq heps
  obtain ⟨vq,h0,h1,hd⟩ := pairRegular_spatial_IVP (sq_nonneg q) hp hpz (Real.log (c*q))
  let uq := pairRegular (q^2) (Real.log (c*q)) (P q)
  let A := fun x : ℝ => (cavityPotential q c x:ℂ)-P q^2
  let A₀ := fun x : ℝ => ((liouvillePotential c x-p₀^2:ℝ):ℂ)
  let Z := fun x : ℝ => (uq x-(u x:ℂ),vq x-(v x:ℂ))
  let Z' := fun x : ℝ => (vq x-(v x:ℂ),A x*uq x-A₀ x*(u x:ℂ))
  have hAc (x : ℝ) (hx : x ∈ Icc 0 R) : ‖A x‖ ≤ K := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold cavityPotential; positivity),norm_pow]
    have hv := cavity_potential_bound hc hq hx.2
    change cavityPotential q c x ≤ _ at hv
    dsimp [K]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hp 2]
  have hAe (x : ℝ) (hx : x ∈ Icc 0 R) : ‖A x-A₀ x‖ ≤ err q := by
    have he : A x-A₀ x = ((cavityPotential q c x-liouvillePotential c x:ℝ):ℂ) - (P q^2-(p₀:ℂ)^2) := by
      simp [A,A₀]; ring
    rw [he]
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real]
    exact add_le_add_left (cavityPotential_error hc hq hx.2) _
  have hh (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt Z (Z' x) (Ici x) x := by
    have hu := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x (hiv.u_right x hx)
    have hv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x (hiv.v_right x hx)
    simpa only [Z,Z',uq,A,A₀,cavityPotential,Pi.sub_apply,Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_mul] using
      (((hd x).1.hasDerivWithinAt.sub hu).prodMk ((hd x).2.hasDerivWithinAt.sub hv))
  have hUc : ContinuousOn u (Icc 0 R) := hiv.u_cont.mono Icc_subset_Ici_self
  have hVc : ContinuousOn v (Icc 0 R) := hiv.v_cont.mono Icc_subset_Ici_self
  have huc : ContinuousOn uq (Icc 0 R) := fun x _ => (hd x).1.continuousAt.continuousWithinAt
  have hvc : ContinuousOn vq (Icc 0 R) := fun x _ => (hd x).2.continuousAt.continuousWithinAt
  have hZ : ContinuousOn Z (Icc 0 R) := (huc.sub (Complex.continuous_ofReal.comp_continuousOn hUc)).prodMk
    (hvc.sub (Complex.continuous_ofReal.comp_continuousOn hVc))
  have hZ0 : ‖Z 0‖ ≤ 0 := by simp [Z,uq,h0,h1,hiv.u_zero,hiv.v_zero]
  have err0 : 0 ≤ err q := by dsimp [err]; positivity
  have hbound (x : ℝ) (hx : x ∈ Ico 0 R) : ‖Z' x‖ ≤ K*‖Z x‖+err q*M := by
    have hx' : x ∈ Icc 0 R := ⟨hx.1,hx.2.le⟩
    rw [Prod.norm_def]
    apply max_le
    · apply (norm_snd_le (Z x)).trans
      linarith [le_mul_of_one_le_left (norm_nonneg (Z x)) hK,mul_nonneg err0 hM0]
    · change ‖A x*uq x-A₀ x*(u x:ℂ)‖ ≤ _
      rw [show A x*uq x-A₀ x*(u x:ℂ)=A x*(uq x-(u x:ℂ))+(A x-A₀ x)*(u x:ℂ) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,Complex.norm_real]
      exact add_le_add (mul_le_mul (hAc _ hx') (norm_fst_le (Z x)) (norm_nonneg _) hK0.le)
        (mul_le_mul (hAe _ hx') (hM x hx') (norm_nonneg _) err0)
  intro x hx
  have HH := norm_le_gronwallBound_of_norm_deriv_right_le hZ (fun x hx => hh x hx.1) hZ0 hbound x hx
  simp only [gronwallBound_of_K_ne_0 hK0.ne',zero_mul,zero_add,sub_zero] at HH
  have Hcap : ‖Z x‖ ≤ cap q := HH.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hK0.le)) 1)
      (div_nonneg (mul_nonneg err0 hM0) hK0.le))
  rw [dist_comm,dist_eq_norm]
  change ‖(uq x,deriv uq x)-((u x:ℂ),(v x:ℂ))‖ < ε
  rw [(hd x).1.deriv]
  exact Hcap.trans_lt heps

/-- For any fixed support size, the pole overlap converges to the bilinear
overlap with the regular solution of the exponential-wall limit equation. -/
theorem cavity_projection_liouville_limit {c p₀ R : ℝ} (hc : 0<c) (hp₀ : 0<p₀)
    (hp₁ : p₀<1/2) (hR : 0 ≤ R) {P : ℝ→ℂ} (hP : Tendsto P atTop (𝓝 (p₀:ℂ)))
    {u v : ℝ→ℝ} (hiv : ABCFormal.DirichletZeroSolution (fun x => liouvillePotential c x-p₀^2) u v)
    {ψ : ℝ→ℝ} (hψ : Continuous ψ) :
    Tendsto (fun q : ℝ => poleInnerOverlap q c R ψ (P q)) atTop
      (𝓝 ((∫ x : ℝ in (0:ℝ)..R, u x*ψ x : ℝ) : ℂ)) := by
  have hh := cavityData_liouville_limit hc hp₀ hp₁ hP hiv hR
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hiv.u_cont.mono (show Icc 0 R ⊆ Ici 0 from Icc_subset_Ici_self))
  have hp : ‖(p₀:ℂ)‖ < 1/2 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀] using hp₁
  have ht : Tendsto (fun q : ℝ => poleInnerOverlap q c R ψ (P q)) atTop
      (𝓝 (∫ x : ℝ in (0:ℝ)..R, (u x:ℂ)*(ψ x:ℂ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => (M+1)*‖ψ x‖)
    · filter_upwards [hP.norm.eventually_le_const hp,hP.eventually_ne (Complex.ofReal_ne_zero.mpr hp₀.ne')] with q hq hn
      obtain ⟨d,_,_,hd⟩ := pairRegular_spatial_IVP (sq_nonneg q) hq hn (Real.log (c*q))
      exact (((continuous_iff_continuousAt.mpr fun x => (hd x).1.continuousAt).mul
        (Complex.continuous_ofReal.comp hψ)).aestronglyMeasurable)
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh 1 zero_lt_one] with q hq
      filter_upwards with x hx
      rw [uIoc_of_le hR] at hx
      have hx' := Ioc_subset_Icc_self hx
      have h := hq x hx'
      rw [dist_comm,dist_eq_norm] at h
      have hd := (norm_fst_le (cavityData q c (P q) x - ((u x:ℂ),(v x:ℂ)))).trans h.le
      have he := norm_sub_norm_le (pairRegular (q^2) (Real.log (c*q)) (P q) x) (u x:ℂ)
      rw [Complex.norm_real] at he
      change ‖pairRegular (q^2) (Real.log (c*q)) (P q) x-(u x:ℂ)‖ ≤ 1 at hd
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (by linarith [hM x hx']) (norm_nonneg _)
    · exact (continuous_const.mul hψ.norm).intervalIntegrable 0 R
    · filter_upwards with x hx
      rw [uIoc_of_le hR] at hx
      exact (continuous_fst.continuousAt.tendsto.comp (hh.tendsto_at (Ioc_subset_Icc_self hx))).mul_const (ψ x:ℂ)
  simpa only [← Complex.ofReal_mul, intervalIntegral.integral_ofReal] using ht

end ABCFormal.PoschlSeries
