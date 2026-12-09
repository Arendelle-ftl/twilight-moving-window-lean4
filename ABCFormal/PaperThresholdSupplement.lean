import ABCFormal.PaperCriteria
import ABCFormal.StripFourier

/-! Endpoint statements with a local numerator. The total density away from the
endpoint is independent of the factorization used to read off its coefficient. -/

noncomputable section
namespace ABCFormal.PaperThresholdSupplement
open Filter Set MeasureTheory
open scoped Topology

/-- The rank-one identity is required only at the endpoint. The rest of the
density can be arbitrary, subject to local continuity and a one-time tail bound. -/
theorem local_rank_one_threshold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {b : ℝ → E} {fp fm J : ℝ → ℂ} {u : ℝ → E} {δ t₀ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn b (Icc 0 δ))
    (hi : IntegrableOn (weightedCut b t₀) (Ioi δ))
    (he : b 0 = Criteria.factor fp fm J u 0)
    (hp : fp 0 ≠ 0) (hm : fm 0 ≠ 0) :
    let C := (Real.sqrt Real.pi / 2 : ℝ) • b 0
    (∀ t, t₀ ≤ t → IntegrableOn (weightedCut b t) (Ioi 0)) ∧
    Tendsto (fun t : ℝ => t^(3/2:ℝ) • laplaceThreshold b t) atTop (𝓝 C) ∧
    (C ≠ 0 ↔ J 0 ≠ 0 ∧ u 0 ≠ 0) := by
  refine ⟨fun _ ht => PaperCriteria.whole_ray_integrable hδ ht hc hi,
    whole_cut_of_local_continuity hδ hc hi, ?_⟩
  simpa only [he, Criteria.leading] using
    (Criteria.leading_ne_zero_iff (overlap := J) (u := u) hp hm)

/-- A square-root representation of the density is needed only on an
arbitrarily short initial part of the left edge. Away from zero the edge
multiplier is recovered by division. Consequently its explicit Fourier phase
is obtained from continuity of the local factor at the endpoint alone. -/
theorem strip_local_sqrt_endpoint {ρ : ℂ → ℂ} {D : ℝ → ℂ} {B : ℝ → ℝ} {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε)
    (hc : ContinuousOn ρ (Ici 0 ×ℂ Icc (-h) 0))
    (ha : DifferentiableOn ℂ ρ (Ioi 0 ×ℂ Ioo (-h) 0))
    (hD : ContinuousWithinAt D (Ici 0) 0)
    (hnear : ∀ s ∈ Icc 0 ε, ρ (((-s : ℝ) : ℂ)*Complex.I) =
      rootEnergy (((-s : ℝ) : ℂ)*Complex.I) * D s)
    (hBi : IntegrableOn B (Ioi 0)) (hB : Tendsto B atTop (𝓝 0))
    (bound : ∀ x : ℝ, 0 ≤ x → ∀ y ∈ Icc (-h) 0,
      ‖ρ ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ B x) :
    Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier ρ t) atTop
      (𝓝 (Complex.exp (-(3*(Real.pi:ℂ)/4)*Complex.I) *
        ((Real.sqrt Real.pi/2) • D 0))) := by
  let v (s : ℝ) : ℂ := ((-s : ℝ) : ℂ)*Complex.I
  let Q (s : ℝ) : ℂ := ρ (v s) / (Real.sqrt s : ℂ)
  let F (s : ℝ) : ℂ := if s = 0 then rootEnergy (-Complex.I)*D 0 else Q s
  have hF₀ : F 0 = rootEnergy (-Complex.I)*D 0 := by simp [F]
  have hv : Continuous v := by dsimp [v]; fun_prop
  have hρ : ContinuousOn (fun s => ρ (v s)) (Icc 0 h) := by
    apply hc.comp hv.continuousOn
    intro s hs
    change 0 ≤ (v s).re ∧ (v s).im ∈ Icc (-h) 0
    simp [v, neg_le_neg hs.2, hs.1]
  have hlocal (s : ℝ) (hs : s ∈ Icc 0 ε) : F s = rootEnergy (-Complex.I)*D s := by
    by_cases hz : s = 0
    · subst s; exact hF₀
    have hn : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.2 (lt_of_le_of_ne hs.1 (Ne.symm hz))).ne'
    dsimp only [F,Q,v]
    rw [ite_eq_right hz, hnear s hs, rootEnergy_rotated s hs.1]
    field_simp
  have hF : ContinuousOn F (Icc 0 h) := by
    intro s hs
    by_cases hz : s = 0
    · subst s
      have heq : F =ᶠ[𝓝[Icc 0 h] 0] (fun s => rootEnergy (-Complex.I)*D s) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with y hy hεy
        exact hlocal y ⟨hy.1,le_of_lt hεy⟩
      exact (continuousWithinAt_const.mul (hD.mono Icc_subset_Ici_self)).congr_of_eventuallyEq
        heq hF₀
    · have hd : ContinuousAt (fun y : ℝ => (Real.sqrt y : ℂ)) s :=
        (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
      have hn : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.2 (lt_of_le_of_ne hs.1 (Ne.symm hz))).ne'
      have hQ : ContinuousWithinAt Q (Icc 0 h) s :=
        (hρ s hs).div hd.continuousWithinAt hn
      apply hQ.congr_of_eventuallyEq _ (ite_eq_right hz)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hz)] with y hy
      exact ite_eq_right hy
  have hedge (s : ℝ) (hs : s ∈ Icc 0 h) : ρ (v s) = (Real.sqrt s:ℂ)*F s := by
    by_cases hz : s = 0
    · subst s
      simpa [v,rootEnergy] using hnear 0 ⟨le_rfl,hε.le⟩
    · have hn : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.2 (lt_of_le_of_ne hs.1 (Ne.symm hz))).ne'
      dsimp only [F,Q]
      rw [ite_eq_right hz]
      field_simp
  have H := fullFourier_strip_endpoint hh hc ha hF hedge hBi hB bound
  rw [hF₀] at H
  rw [← fourierLead_phase]
  exact H

/-- A translation by an arbitrary real threshold, in the original physical
energy variable. No sign or integrability assumptions are needed for the
translation identity, with the usual Bochner integral convention. -/
theorem fourier_from_threshold (θ t : ℝ) (ρ : ℂ → ℂ) :
    (∫ E : ℝ in Ioi θ, Complex.exp (-Complex.I*(E:ℂ)*t)*ρ ((E-θ:ℝ):ℂ)) =
      Complex.exp (-Complex.I*(θ:ℂ)*t) * fullFourier ρ t := by
  let f (w : ℝ) := Complex.exp (-Complex.I*((w+θ:ℝ):ℂ)*t) * ρ w
  have he := (measurePreserving_add_right volume (-θ)).setIntegral_preimage_emb
    (Homeomorph.addRight (-θ)).measurableEmbedding f (Ioi 0)
  have hs : (fun E : ℝ => E + -θ) ⁻¹' Ioi 0 = Ioi θ := by
    ext E
    change 0 < E + -θ ↔ θ < E
    simpa only [← sub_eq_add_neg] using (sub_pos : 0 < E - θ ↔ θ < E)
  rw [hs] at he
  have hide : (∫ E : ℝ in Ioi θ, Complex.exp (-Complex.I*(E:ℂ)*t)*ρ ((E-θ:ℝ):ℂ)) =
      ∫ w : ℝ in Ioi 0, f w := by simpa only [f, ← sub_eq_add_neg, sub_add_cancel] using he
  rw [hide, fullFourier, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w _
  dsimp only [f]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The coefficient-ten test can be stated directly for physical solutions.
The quantifier on X ranges over all functions on the parameter space, and the
crossing equality is only required eventually. No inverse or arbitrary value
below the tangency has to be specified in the statement. -/
theorem exists_crossing_ten_iff {ι : Type*} {l : Filter ι} {A d Γ S : ι → ℝ}
    (hS : Tendsto S l atTop)
    (hp : ∀ᶠ i in l, 0 < A i ∧ 0 < d i ∧ 0 < Γ i)
    (hw : Tendsto (fun i => Real.log (1/Γ i)/S i) l (𝓝 2)) :
    (∃ X : ι → ℝ, (∀ᶠ i in l, 3 < X i ∧
       A i * Real.exp (-(X i)/2) = d i*(Γ i/X i)^(3/2:ℝ)) ∧
       Tendsto (fun i => X i/S i) l (𝓝 10)) ↔
    Tendsto (fun i => Real.log (A i/d i)/S i) l (𝓝 2) := by
  let X₀ i := Action.lateRoot (Action.balanceData (A i) (d i) (Γ i))
  have hcrit := Action.coefficient_ten_iff (a := A) (d := d) hS hw
  constructor
  · rintro ⟨X, hX, hten⟩
    apply hcrit.mp
    apply hten.congr'
    filter_upwards [hp, hX] with i hi hx
    rw [((PaperCriteria.late_envelope_iff hi.1 hi.2.1 hi.2.2).mp hx).2]
  · intro htail
    refine ⟨X₀, ?_, hcrit.mpr htail⟩
    have hroot := Action.eventually_unique_envelope hS
      (by norm_num : (0:ℝ) < 2*2+3*2) hp htail hw
    exact hroot.mono fun i hi => (hi (X₀ i)).mpr rfl

/-- The two criteria for one family of densities with arbitrary tails.
Every local interval and reference time may depend on the parameter. Only
the eventual positivity of the two physical amplitudes and the width is used
in the crossing statement. -/
theorem family_local_threshold_crossing
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {l : Filter ι} {b u : ι → ℝ → E} {fp fm J : ι → ℝ → ℂ}
    {δ t₀ A Γ S : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (hc : ∀ i, ContinuousOn (b i) (Icc 0 (δ i)))
    (hi : ∀ i, IntegrableOn (weightedCut (b i) (t₀ i)) (Ioi (δ i)))
    (he : ∀ i, b i 0 = Criteria.factor (fp i) (fm i) (J i) (u i) 0)
    (hF : ∀ i, fp i 0 ≠ 0 ∧ fm i 0 ≠ 0)
    (hS : Tendsto S l atTop)
    (hp : ∀ᶠ i in l, 0 < A i ∧ 0 < Γ i ∧ J i 0 ≠ 0 ∧ u i 0 ≠ 0)
    (hw : Tendsto (fun i => Real.log (1/Γ i)/S i) l (𝓝 2)) :
    let C (i : ι) := (Real.sqrt Real.pi / 2 : ℝ) • b i 0
    (∀ i, (∀ t, t₀ i ≤ t → IntegrableOn (weightedCut (b i) t) (Ioi 0)) ∧
      Tendsto (fun t : ℝ => t^(3/2:ℝ) • laplaceThreshold (b i) t) atTop (𝓝 (C i)) ∧
      (C i ≠ 0 ↔ J i 0 ≠ 0 ∧ u i 0 ≠ 0)) ∧
    ((∃ X : ι → ℝ, (∀ᶠ i in l, 3 < X i ∧ A i * Real.exp (-(X i)/2) =
        ‖C i‖*(Γ i/X i)^(3/2:ℝ)) ∧ Tendsto (fun i => X i/S i) l (𝓝 10)) ↔
      Tendsto (fun i => Real.log (A i/‖C i‖)/S i) l (𝓝 2)) := by
  have hfixed := fun i => local_rank_one_threshold (hδ i) (hc i) (hi i) (he i)
    (hF i).1 (hF i).2
  refine ⟨hfixed, exists_crossing_ten_iff hS ?_ hw⟩
  exact hp.mono fun i h => ⟨h.1, norm_pos_iff.2 ((hfixed i).2.2.mpr h.2.2), h.2.1⟩

end ABCFormal.PaperThresholdSupplement
