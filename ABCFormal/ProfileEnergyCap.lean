import ABCFormal.ProfilePropagation

/-! The value coordinate on its own natural scale; this refines the
vanishing value-coordinate limit on the much larger terminal-slope scale.
It is used at the Robin boundary of a capped half-line. -/
noncomputable section
namespace ABCFormal.ProfileEnergy
open Set Filter MeasureTheory ProfileTransfer ProfileBasis ProfilePropagation
open scoped Topology Interval

theorem value_paths {U : ℝ → ℝ} (h : FiniteProfile U) {D : ℝ} (hD : 0<D)
    (hU : ∀ x∈Icc 0 D, 0≤U x)
    (mass : ∀ s t : ℝ, 0≤s → s<t → t≤D → 0<∫ x in s..t, U x)
    {Z : ℝ → ℂ} {z : ℂ} (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun q => (neumann h q).y (Z q) D / (c h q D:ℂ)) atTop (𝓝 1) ∧
    Tendsto (fun q => (dirichlet h q).y (Z q) D / (c h q D:ℂ)) atTop (𝓝 0) := by
  let R := ‖z‖+1
  have hR : 0≤R := by dsimp [R]; positivity
  have hzR : ∀ᶠ q in atTop, ‖Z q‖ ≤ R := hz.norm.eventually_le_const (by dsimp [R];linarith)
  have hp (q x : ℝ) (hx : x∈Icc 0 D) : 0<c h q x :=
    zero_lt_one.trans_le ((positive_monotone h hU q).1 x hx)
  have hm := fun q => (positive_monotone h hU q).2.2.1
  have hg (u : ℝ) (hu : u∈Icc 0 D) (t : ℝ) (ht : t∈Icc 0 D) (hlt : u<t) :=
    ratio_tendsto h hU mass hu.1 hlt ht.2
  have e (ε : ℝ) (hε : 0<ε) : ∀ᶠ q in atTop, ∀ x∈Icc 0 D,
      ‖Pair.ratio ((neumann h q).y (Z q)) (c h q) x-1‖ < ε := by
    filter_upwards [uniform_energy hD.le (neumann_pair h) hp hm hg R ε hε,hzR] with q hq hqp
    exact fun x hx => (hq _ hqp x hx).1
  have hA : Tendsto (fun q => (neumann h q).y (Z q) D/(c h q D:ℂ)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [e ε hε] with q hq
    simpa only [dist_eq_norm, Pair.ratio] using hq D (right_mem_Icc.mpr hD.le)
  have hI := inverse_mass hD.le (continuous_c h) (c_zero h) hp hm hg
  have hs : Tendsto (fun q => (dirichlet h q).y (Z q) D/(neumann h q).y (Z q) D) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hI.const_mul 4)
    filter_upwards [e (1/2) (by norm_num)] with q hq
    simpa only [inv_pow] using (dirichlet_companion (D:=D) h q (Z q)).reduction_bound
      (neumann_pair h q (Z q)) hD.le (hp q) hq
  refine ⟨hA,?_⟩
  have hh := hs.mul hA
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [hA.eventually_ne one_ne_zero] with q hq
  have hn : (neumann h q).y (Z q) D ≠ 0 := by intro he; exact hq (by simp [he])
  field_simp [hn]

end ABCFormal.ProfileEnergy
