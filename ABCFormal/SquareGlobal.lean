import ABCFormal.SquareAxis
import ABCFormal.SquareHigh
import ABCFormal.SquareEntire
import ABCFormal.StripFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Global Fourier endpoint for the normalized ground-state survival density
of the offset and unshifted square barriers. The integral extends to infinity. -/
noncomputable section
open Set Filter MeasureTheory Complex Twilight
open scoped Topology
namespace ABCFormal.Square

private theorem strip_majorant {ρ : ℂ → ℂ} {d R C : ℝ}
    (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hc : ContinuousOn ρ (Ici 0 ×ℂ Icc (-d) 0))
    (hi : ∀ z : ℂ, R ≤ z.re → z.im ∈ Icc (-d) 0 → ‖ρ z‖ ≤ C/z.re^2) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧ Tendsto B atTop (𝓝 0) ∧
      ∀ x : ℝ, 0 ≤ x → ∀ y ∈ Icc (-d) 0, ‖ρ ((x:ℂ)+(y:ℂ)*I)‖ ≤ B x := by
  let S := Icc 0 R ×ℂ Icc (-d) 0
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (hc.mono (fun _ h => ⟨h.1.1,h.2⟩))
  let K := max M 0*(1+R^2) + 2*C
  have hK : 0 ≤ max M 0*(1+R^2) := by positivity
  refine ⟨fun x => K*(1+x^2)⁻¹,(integrable_inv_one_add_sq.const_mul K).integrableOn,?_,?_⟩
  · have hh := tendsto_atTop_add_const_left atTop 1
      (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0) : Tendsto (fun x:ℝ=>x^2) atTop atTop)
    simpa using (tendsto_inv_atTop_zero.comp hh).const_mul K
  · intro x hx y hy
    let z := ((x:ℂ)+(y:ℂ)*I)
    have hre : z.re=x := by simp [z]
    have him : z.im=y := by simp [z]
    change ‖ρ z‖ ≤ K*(1+x^2)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    by_cases h : x ≤ R
    · have hm := (hM z (show z∈S by change z.re ∈ Icc 0 R ∧ z.im ∈ Icc (-d) 0; rw [hre,him]; exact ⟨⟨hx,h⟩,hy⟩)).trans (le_max_left M 0)
      have hh := mul_le_mul hm (show 1+x^2 ≤ 1+R^2 by gcongr) (by positivity) (le_max_right M 0)
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    · have hrx : R ≤ x := (not_le.mp h).le
      have hp : 0<x := by linarith
      have his := hi z (hre ▸ hrx) (him ▸ hy)
      rw [hre,le_div_iff₀ (sq_pos_of_pos hp)] at his
      have hxs : 1 ≤ x^2 := by nlinarith [sq_nonneg (x-1)]
      have ha := mul_le_mul_of_nonneg_left hxs (norm_nonneg (ρ z))
      dsimp [K]
      nlinarith

set_option maxHeartbeats 1600000 in
private theorem ground_full_of_strip {s β L R C : ℝ}
    (hs : 0≤s) (hb : 0<β) (hL : 0<L) (hR : 1≤R) (hC : 0<C)
    (hA : ∀ z, AnalyticAt ℂ (modeOverlap s) z)
    (hh : ∀ z : ℂ, R≤z.re → |z.im|≤1 → 1/2 ≤ ‖delta s β L z‖ ∧
      ‖energySqrt z*(2*survivalFactor s β L z)‖≤C/z.re^2) :
    Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier
      (fun z => energySqrt z*(2*survivalFactor s β L z)) t) atTop
      (𝓝 (fourierLead (2*survivalFactor s β L 0))) := by
  obtain ⟨c,d',hc,hd',hδ⟩ := delta_compact_strip hs hb hL R (by linarith)
  let d := min d' 1
  have hd : 0<d := lt_min hd' (by norm_num)
  let S := Ici 0 ×ℂ Icc (-d) 0
  have hstrip {z : ℂ} (hz : z∈S) : |z.im| ≤ d := by rw [abs_of_nonpos hz.2.2]; linarith [hz.2.1]
  have hne {z : ℂ} (hz : z∈S) : delta s β L z ≠ 0 := by
    by_cases hr : z.re≤R
    · have h := hδ z ⟨hz.1,hr⟩ ((hstrip hz).trans (min_le_left ..))
      rintro hz'
      rw [hz',zero_re] at h
      linarith
    · exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
        (hh z (not_le.mp hr).le ((hstrip hz).trans (min_le_right ..))).1)
  let A := fun z => 2*survivalFactor s β L z
  have han {z : ℂ} (hz : z∈S) : AnalyticAt ℂ A z :=
    analyticAt_const.mul (((hA z).pow 2).div (analyticAt_const.mul (delta_analytic ..))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (hne hz)))
  let ρ := fun z => rootEnergy z*A z
  have hρ : ContinuousOn ρ S := fun z hz =>
    ((rootEnergy_regular hz.1).mul (han hz).continuousAt).continuousWithinAt
  have hdiff : DifferentiableOn ℂ ρ (Ioi 0 ×ℂ Ioo (-d) 0) := by
    intro z hz
    have hz' : z∈S := ⟨(show 0<z.re from hz.1).le,hz.2.1.le,hz.2.2.le⟩
    exact ((differentiableAt_id.cpow_const (c:=(1/2:ℂ)) (Or.inl hz.1)).mul
      (han hz').differentiableAt).differentiableWithinAt
  let f := fun u : ℝ => ((-u:ℝ):ℂ)*I
  have hf : Continuous f := Complex.continuous_ofReal.comp continuous_neg |>.mul continuous_const
  have hfS {u : ℝ} (hu : u∈Icc 0 d) : f u∈S := by
    change 0 ≤ (f u).re ∧ -d ≤ (f u).im ∧ (f u).im ≤ 0
    simpa [f] using (show 0 ≤ (0:ℝ) ∧ -d ≤ -u ∧ -u ≤ 0 from ⟨le_rfl,neg_le_neg hu.2,neg_nonpos.mpr hu.1⟩)
  let F := fun u => rootEnergy (-I)*A (f u)
  have hF : ContinuousOn F (Icc 0 d) := fun u hu =>
    (continuousAt_const.mul ((han (hfS hu)).continuousAt.comp' hf.continuousAt)).continuousWithinAt
  have hleft (u : ℝ) (hu : u∈Icc 0 d) : ρ (f u) = (Real.sqrt u:ℂ)*F u := by
    dsimp only [ρ,F,f]
    rw [rootEnergy_rotated u hu.1]; ring
  obtain ⟨B,hBi,hBl,hB⟩ := strip_majorant (ρ:=ρ) (d:=d) hR hC.le hρ (fun z hz hy =>
    (hh z hz ((hstrip (z:=z) ⟨(by linarith : 0≤z.re), hy⟩).trans (min_le_right ..))).2)
  have H := fullFourier_strip_endpoint (ρ:=ρ) (F:=F) (B:=B) hd hρ hdiff hF hleft hBi hBl hB
  simpa only [ρ,A,fourierLead,F,f,neg_zero,ofReal_zero, zero_mul] using! H

/-- The normalized boxed-sine survival density of the matched model on the
whole physical continuum has a nonzero complex t⁻³ᐟ² coefficient, also
when the exterior floor is below the bottom of the well. -/
theorem full_ground_survival_endpoint {s β L : ℝ} (hs : 0≤s) (hb : 0<β) (hL : 0<L) :
    fourierLead (2*survivalFactor s β L 0) ≠ 0 ∧
    Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier
      (fun z => energySqrt z*(2*survivalFactor s β L z)) t) atTop
      (𝓝 (fourierLead (2*survivalFactor s β L 0))) := by
  obtain ⟨R,C,hR,hC,hhi⟩ := high_strip_control s β L
  refine ⟨(fourierLead_ne_zero_iff _).mpr (mul_ne_zero (by norm_num) ?_),
    ground_full_of_strip hs hb hL hR hC (modeOverlap_analytic_all s) hhi⟩
  apply div_ne_zero (pow_ne_zero _ (modeOverlap_zero_ne hs))
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simpa only [Complex.ofReal_zero] using delta_ne_real hs hb hL (le_refl (0:ℝ))

end ABCFormal.Square
