import ABCFormal.PoschlContinuum
import ABCFormal.StripDecay

/-! The full Fourier endpoint with no energy cutoff for the matched
Pöschl–Teller density. A momentum-space projection can integrate a compact
source or a preparation with an exponentially decreasing spatial tail. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex MeasureTheory
open scoped Topology

theorem pair_full_endpoint {g : ℝ} (hg : 0≤g) (B : ℝ) {A D : ℂ → ℂ}
    (hA : ∀ p : ℂ, |p.im|<1/2 → AnalyticAt ℂ A p)
    (hD : AnalyticAt ℂ D 0)
    (he : ∀ᶠ p : ℂ in 𝓝 0, jostPairDensity g B A p = p*D p)
    {T C : ℝ} (hC : 0≤C)
    (hhi : ∀ p : ℂ, |p.im|≤1/4 → T≤|p.re| → |p.re| * ‖A p‖ ≤ C) :
    Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier
      (fun z => jostPairDensity g B A (rootEnergy z)) t) atTop (𝓝 (fourierLead (D 0))) := by
  obtain ⟨R,K,hR,hK,hh⟩ := pair_density_high hg B A hC hhi
  obtain ⟨d₁,hd₁,hcomp⟩ := jost_compact_energy_strip hg B 0 R
  let f := fun s : ℝ => ((-s:ℝ):ℂ)*I
  have hf : Continuous f := (Complex.continuous_ofReal.comp continuous_neg).mul continuous_const
  have hZ : rootEnergy (f 0) = 0 := by simp [f,rootEnergy]
  let P := fun s : ℝ => rootEnergy (f s)
  have hPc (s : ℝ) : ContinuousAt P s :=
    (rootEnergy_regular (z:=f s) (by simp [f])).comp hf.continuousAt
  have hp0 : Tendsto P (𝓝 0) (𝓝 0) := hZ ▸ (hPc 0).tendsto
  obtain ⟨ε,hε,hsmall⟩ := Metric.eventually_nhds_iff.mp (hp0.eventually (he.and hD.eventually_analyticAt))
  let d := min (min d₁ (1/4)) (ε/2)
  have hd : 0<d := lt_min (lt_min hd₁ (by norm_num)) (by positivity)
  have hd₁' : d≤d₁ := (min_le_left ..).trans (min_le_left ..)
  have hdq : d≤1/4 := (min_le_left ..).trans (min_le_right ..)
  have hdε : d≤ε/2 := min_le_right .. 
  let S := Ici 0 ×ℂ Icc (-d) 0
  have him {z : ℂ} (hz : z∈S) : |z.im|≤d := by rw [abs_of_nonpos hz.2.2]; linarith [hz.2.1]
  have hpstrip {z : ℂ} (hz : z∈S) :
      |(rootEnergy z).im|<1/2 ∧ rightJost g B (rootEnergy z) 0≠0 ∧
      rightJost g B (-(rootEnergy z)) 0≠0 := by
    by_cases h : z.re≤R
    · exact hcomp z ⟨hz.1,h⟩ ((him hz).trans hd₁')
    · obtain ⟨h1,h2,h3,_⟩ := hh z (not_le.mp h).le ((him hz).trans hdq)
      exact ⟨by linarith,h2,h3⟩
  have hpair {p : ℂ} (hp : |p.im|<1/2) (hJ : rightJost g B p 0≠0)
      (hM : rightJost g B (-p) 0≠0) : AnalyticAt ℂ (jostPairDensity g B A) p := by
    by_cases h0 : p=0
    · subst p; exact (analyticAt_id.mul hD).congr (he.mono fun _ h => h.symm)
    have hmn : |(-p).im|<1/2 := by simpa using hp
    have hi : AnalyticAt ℂ (fun q : ℂ => -q) p := analyticAt_id.neg
    have hj := rightJost_analytic_strip hg B 0 (abs_lt.mp hp).1
    have hm := (rightJost_analytic_strip hg B 0 (abs_lt.mp hmn).1).comp hi
    exact (((hm.mul (hA p hp)).sub (hj.mul ((hA (-p) hmn).comp hi))).pow 2).div
      (((analyticAt_const.mul analyticAt_id).mul hj).mul hm)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) h0) hJ) hM)
  let ρ := fun z => jostPairDensity g B A (rootEnergy z)
  have hc : ContinuousOn ρ S := by
    intro z hz
    obtain ⟨h1,h2,h3⟩ := hpstrip hz
    exact ((hpair h1 h2 h3).continuousAt.comp (rootEnergy_regular hz.1)).continuousWithinAt
  have hdif : DifferentiableOn ℂ ρ (Ioi 0 ×ℂ Ioo (-d) 0) := by
    intro z hz
    have hz' : z∈S := ⟨(show 0<z.re from hz.1).le,hz.2.1.le,hz.2.2.le⟩
    obtain ⟨h1,h2,h3⟩ := hpstrip hz'
    exact ((hpair h1 h2 h3).differentiableAt.comp z
      (differentiableAt_id.cpow_const (c:=(1/2:ℂ)) (Or.inl hz.1))).differentiableWithinAt
  let F := fun s => rootEnergy (-I)*D (P s)
  have hs {s : ℝ} (h : s∈Icc 0 d) : dist s 0 < ε := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h.1]; linarith [h.2]
  have hF : ContinuousOn F (Icc 0 d) := fun s h =>
    (continuousAt_const.mul ((hsmall (hs h)).2.continuousAt.comp (hPc s))).continuousWithinAt
  have hleft (s : ℝ) (h : s∈Icc 0 d) : ρ (f s) = (Real.sqrt s:ℂ)*F s := by
    change jostPairDensity g B A (P s) = _
    rw [(hsmall (hs h)).1]
    change rootEnergy (((-s:ℝ):ℂ)*I)*D (P s) = _ 
    rw [rootEnergy_rotated s h.1]; ring
  obtain ⟨M,hMi,hMl,hM⟩ := ABCFormal.strip_decay_majorant hR hK hc (fun z hr hy =>
    (hh z hr ((him (z:=z) ⟨(by linarith : 0≤z.re),hy⟩).trans hdq)).2.2.2)
  have H := fullFourier_strip_endpoint hd hc hdif hF hleft hMi hMl hM
  simpa only [F,P,hZ,fourierLead] using H

end ABCFormal.PoschlSeries
