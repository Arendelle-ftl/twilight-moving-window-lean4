import ABCFormal.ProfileActionContourBound
import ABCFormal.ProfileActionSource

/-! Passage from pointwise Green-jump asymptotics to the norm of the
spatial error, with a bound uniform in the detector coordinate. -/
noncomputable section
namespace ABCFormal.ProfileDetector
open Set Filter Complex MeasureTheory
open scoped Topology Interval

private theorem fourierLead_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun x => fourierLead (f x)) := by
  unfold fourierLead
  fun_prop

private theorem error_measurable {f g : ℝ → ℂ} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) (c : ℝ) : StronglyMeasurable (fun x => ‖c • f x - g x‖^2) :=
  ((hf.fun_const_smul c).fun_sub hg).norm.fun_pow 2

set_option maxHeartbeats 1000000 in
theorem strong_from_bound {a r K : ℝ} (ha : 0≤a) (hr : 0<r)
    (A ρ : ℝ→ℂ→ℂ)
    (hA : ContinuousOn (fun u : ℝ × ℂ => A u.1 u.2) (univ ×ˢ (Ici 0 ×ℂ Icc (-r) 0)))
    (hρ : ContinuousOn (fun u : ℝ × ℂ => ρ u.1 u.2) (univ ×ˢ (Ici 0 ×ℂ Icc (-r) 0)))
    (htall : ∀ᶠ t : ℝ in atTop, ∀ x∈Icc 0 a, ‖t^(3/2:ℝ) • fullFourier (ρ x) t‖≤K)
    (hpoint : ∀ x : ℝ, Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier (ρ x) t) atTop
      (𝓝 (fourierLead (A x 0)))) :
    Tendsto (fun t:ℝ => Real.sqrt (∫ x in (0:ℝ)..a,
      ‖t^(3/2:ℝ) • fullFourier (ρ x) t-fourierLead (A x 0)‖^2)) atTop (𝓝 0) := by
  let S := Ici 0 ×ℂ Icc (-r) 0
  have hL (x : ℝ) (hx : x∈Icc 0 a) : ‖fourierLead (A x 0)‖≤K :=
    le_of_tendsto (hpoint x).norm (htall.mono (fun _ h => h x hx))
  let E := fun u : ℝ => ((max 0 u:ℝ):ℂ)
  have hE : Continuous E := Complex.continuous_ofReal.comp (continuous_const.max continuous_id)
  have hEs (u : ℝ) : E u∈S := by
    change 0≤(E u).re ∧ -r≤(E u).im ∧ (E u).im≤0
    simpa [E] using And.intro (le_max_left 0 u) (le_of_lt hr)
  have hP : Continuous (fun t : ℝ × ℝ => ρ t.1 (E t.2)) := hρ.comp_continuous
    (continuous_fst.prodMk (hE.comp continuous_snd)) (fun _ => ⟨mem_univ _,hEs _⟩)
  have hmeas (t : ℝ) : StronglyMeasurable (fun x => fullFourier (ρ x) t) := by
    let G := fun s : ℝ × ℝ => Complex.exp (-I*(s.2:ℂ)*t)*ρ s.1 (E s.2)
    have cG : Continuous G := by apply Continuous.mul _ hP; fun_prop
    have he : (fun x => fullFourier (ρ x) t) = (fun x => ∫ y in Ioi (0:ℝ), G (x,y)) := by
      funext x
      unfold fullFourier
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp [G,E,max_eq_right (le_of_lt (show 0<y from hy))]
    rw [he]
    exact cG.stronglyMeasurable.integral_prod_right'

  have hlead : Continuous (fun x => fourierLead (A x 0)) := by
    have hc : Continuous (fun x : ℝ => A x 0) := hA.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _,show (0:ℂ)∈S from by change (0:ℝ)≤0 ∧ -r≤0 ∧ (0:ℝ)≤0; exact ⟨le_rfl,neg_nonpos.mpr hr.le,le_rfl⟩⟩)
    exact fourierLead_continuous hc
  have Ht : Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..a,
      ‖t^(3/2:ℝ) • fullFourier (ρ x) t - fourierLead (A x 0)‖^2) atTop (𝓝 (∫ _ in (0:ℝ)..a, (0:ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (K+K)^2)
    · exact Eventually.of_forall fun t => (error_measurable (hmeas t) hlead.stronglyMeasurable
        (t ^ (3/2:ℝ))).aestronglyMeasurable
    · filter_upwards [htall] with t ht
      filter_upwards with x hx
      have hx' := Ioc_subset_Icc_self (uIoc_of_le ha ▸ hx)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (ht x hx') (hL x hx'))) _
    · exact intervalIntegrable_const
    · filter_upwards with x _
      simpa using ((hpoint x).sub_const (fourierLead (A x 0))).norm.pow 2
  simpa [Function.comp_def] using! Real.continuous_sqrt.continuousAt.tendsto.comp Ht

end ABCFormal.ProfileDetector
