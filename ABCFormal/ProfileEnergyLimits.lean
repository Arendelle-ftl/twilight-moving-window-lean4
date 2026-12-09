import ABCFormal.ProfileEnergy

/-! Uniform-in-energy transfer limits. The sine column is recovered from the
same Neumann column by reduction of order, without reflection of the profile. -/
noncomputable section
namespace ABCFormal.ProfileEnergy
open Set Filter MeasureTheory
open scoped Topology Interval

/-- Estimates uniform over both the complex energy disk and the whole spatial
interval. The second conclusion estimates the spatial derivative of the ratio. -/
theorem uniform_energy {D : ℝ} (hD : 0≤D)
    {V c v : ℝ → ℝ → ℝ} {w j : ℝ → ℂ → ℝ → ℂ}
    (h : ∀ q z, Pair (V q) z D (c q) (v q) (w q z) (j q z))
    (hp : ∀ q x, x∈Icc 0 D → 0<c q x)
    (hm : ∀ q, MonotoneOn (c q) (Icc 0 D))
    (hg : ∀ u ∈ Icc 0 D, ∀ t ∈ Icc 0 D, u<t →
      Tendsto (fun q => c q u/c q t) atTop (𝓝 0)) (R ε : ℝ) (hε : 0<ε) :
    ∀ᶠ q in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ∀ x∈Icc 0 D,
      ‖Pair.ratio (w q z) (c q) x-1‖ < ε ∧ ‖Pair.slope (w q z) (j q z) (c q) (v q) D‖ < ε := by
  have cc := fun q => (h q 0).c_cont
  let m := fun q => ∫ t in (0:ℝ)..D, row (c q) t
  have hm0 : Tendsto m atTop (𝓝 0) := mass_tendsto hD cc hp hm hg
  have hr0 := row_tendsto (right_mem_Icc.mpr hD) cc hp hm hg
  have h₀ : Tendsto (fun q => R*m q) atTop (𝓝 0) := by simpa using hm0.const_mul R
  have h₁ : Tendsto (fun q => 2*R*m q) atTop (𝓝 0) := by simpa using hm0.const_mul (2*R)
  have h₂ : Tendsto (fun q => 2*R*row (c q) D) atTop (𝓝 0) := by simpa using hr0.const_mul (2*R)
  filter_upwards [h₀.eventually_le_const (by norm_num : (0:ℝ)<1/2), h₁.eventually_lt_const hε,
    h₂.eventually_lt_const hε] with q hs h1 h2
  intro z hz x hx
  have hm' : 0 ≤ m q := intervalIntegral.integral_nonneg hD (fun t ht => row_nonneg ht.1)
  have hh := (h q z).estimates (hp q) hD ((mul_le_mul_of_nonneg_right hz hm').trans hs) hx
  exact ⟨hh.1.trans_lt (lt_of_le_of_lt (by gcongr) h1),
    hh.2.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr) (row_nonneg hD)) h2)⟩

/-- Along an arbitrary convergent complex-energy path, first column limits
at the far edge, normalized by the *zero-energy terminal slope*. -/
theorem neumann_path {D : ℝ} (hD : 0≤D)
    {V c v : ℝ → ℝ → ℝ} {w j : ℝ → ℂ → ℝ → ℂ}
    (h : ∀ q z, Pair (V q) z D (c q) (v q) (w q z) (j q z))
    (hp : ∀ q x, x∈Icc 0 D → 0<c q x)
    (hm : ∀ q, MonotoneOn (c q) (Icc 0 D))
    (hg : ∀ u ∈ Icc 0 D, ∀ t ∈ Icc 0 D, u<t →
      Tendsto (fun q => c q u/c q t) atTop (𝓝 0))
    (hedge : Tendsto (fun q => c q D/v q D) atTop (𝓝 0))
    (hv : ∀ᶠ q in atTop, v q D ≠ 0) {Z : ℝ → ℂ} {z : ℂ} (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun q => w q (Z q) D/(v q D:ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun q => j q (Z q) D/(v q D:ℂ)) atTop (𝓝 1) := by
  let R := ‖z‖+1
  have hR : 0≤R := by dsimp [R]; positivity
  have hzR : ∀ᶠ q in atTop, ‖Z q‖ ≤ R := hz.norm.eventually_le_const (by dsimp [R];linarith)
  have h1 : Tendsto (fun q => Pair.ratio (w q (Z q)) (c q) D) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [uniform_energy hD h hp hm hg R ε hε,hzR] with q hq hzq
    simpa only [dist_eq_norm] using (hq _ hzq D (right_mem_Icc.mpr hD)).1
  have h2 : Tendsto (fun q => Pair.slope (w q (Z q)) (j q (Z q)) (c q) (v q) D) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [uniform_energy hD h hp hm hg R ε hε,hzR] with q hq hzq
    simpa only [dist_eq_norm,sub_zero] using (hq _ hzq D (right_mem_Icc.mpr hD)).2
  have hc : Tendsto (fun q => (c q D:ℂ)/(v q D:ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_div] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hedge
  constructor
  · have hh := h1.mul hc
    simp only [one_mul] at hh
    apply hh.congr'
    filter_upwards with q
    dsimp only [Pair.ratio]
    field_simp [Complex.ofReal_ne_zero.mpr (hp q D (right_mem_Icc.mpr hD)).ne']
  · have hh := h1.add (h2.mul hc)
    simp only [mul_zero,add_zero] at hh
    apply hh.congr'
    filter_upwards [hv] with q hq
    dsimp only [Pair.ratio,Pair.slope]
    field_simp [Complex.ofReal_ne_zero.mpr hq, Complex.ofReal_ne_zero.mpr (hp q D (right_mem_Icc.mpr hD)).ne']; ring

/-- The reduction-of-order integral tends to zero even with arbitrarily flat
endpoints; only strictly ordered zero-column growth is needed. -/
theorem inverse_mass {D : ℝ} (hD : 0≤D) {c : ℝ → ℝ → ℝ}
    (hc : ∀ q, Continuous (c q)) (h0 : ∀ q, c q 0=1)
    (hp : ∀ q x, x∈Icc 0 D → 0<c q x)
    (hm : ∀ q, MonotoneOn (c q) (Icc 0 D))
    (hg : ∀ u ∈ Icc 0 D, ∀ t ∈ Icc 0 D, u<t →
      Tendsto (fun q => c q u/c q t) atTop (𝓝 0)) :
    Tendsto (fun q => ∫ t in (0:ℝ)..D, (c q t)⁻¹^2) atTop (𝓝 0) := by
  have H := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (l:=atTop) (a:=0) (b:=D) (f:=fun _ : ℝ => (0:ℝ))
    (F:=fun q u => (c q u)⁻¹^2) (fun _ => (1:ℝ))
    (Eventually.of_forall fun q => (((hc q).measurable.inv).pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun q => ae_of_all _ fun t ht => by
      rw [uIoc_of_le hD] at ht
      have h1 := hm q (left_mem_Icc.mpr hD) (Ioc_subset_Icc_self ht) ht.1.le
      rw [h0] at h1
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff₀ (inv_nonneg.mpr (hp q t (Ioc_subset_Icc_self ht)).le)).mpr (inv_le_one_of_one_le₀ h1))
    (intervalIntegrable_const)
    (ae_of_all _ fun t ht => by
      rw [uIoc_of_le hD] at ht
      simpa [h0] using (hg 0 (left_mem_Icc.mpr hD) t (Ioc_subset_Icc_self ht) ht.1).pow 2)
  simpa using H
end ABCFormal.ProfileEnergy
