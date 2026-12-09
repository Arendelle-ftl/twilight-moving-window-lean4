import ABCFormal.PaperEvolution

/-! The positive-energy integral represents the evolved normalized Hilbert
vector almost everywhere. Its finite-energy truncations converge uniformly on
the entire product of the closed well with real time. -/
noncomputable section

namespace ABCFormal.PaperEvolution
open MeasureTheory Filter Set Complex ProfileModel ProfileModel.Barrier ProfilePoleCap
open MovingGreen MovingEvolution
open scoped Topology Interval

/-- Integral over the measured energy interval `(0,T]`. -/
def truncatedWave (A : ℝ → ℂ → ℂ) (T : ℝ) (u : ℝ × ℝ) : ℂ :=
  ∫ E in Ioc 0 T, energyPhase E u.2 * (rootEnergy (E:ℂ) * A u.1 E)

/-- Continuous-energy integral at a space-time point `(x,t)`. -/
def spectralWave (A : ℝ → ℂ → ℂ) (u : ℝ × ℝ) : ℂ :=
  fullFourier (fun z => rootEnergy z * A u.1 z) u.2

/-- One cutoff suffices for every point in the closed well and every time,
even though the unitary evolution itself is an L² equivalence class. -/
theorem uniform_truncation {a : ℝ} {A : ℝ → ℂ → ℂ} (H : UniformEnergyIntegral a A) :
    TendstoUniformlyOn (truncatedWave A) (spectralWave A) atTop (Icc 0 a ×ˢ univ) := by
  obtain ⟨R,C,hR,_,bound⟩ := H.2
  have hlim : Tendsto (fun T : ℝ => C*T^(-(1/2):ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).const_mul C
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop R,hlim.eventually_lt_const hε] with T hT hsmall
  rintro ⟨x,t⟩ ⟨hx,-⟩
  let f := fun E : ℝ => energyPhase E t * (rootEnergy (E:ℂ) * A x E)
  have hs := H.1 x hx t
  have hpos := (hR.trans_le hT).le
  have hsplit : (∫ E in Ioi 0, f E) = (∫ E in Ioc 0 T, f E) + ∫ E in Ioi T, f E := by
    conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hpos]
    exact setIntegral_union (Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy))
      measurableSet_Ioi (hs.mono_set (fun _ h => h.1)) (hs.mono_set (Ioi_subset_Ioi hpos))
  change dist (∫ E in Ioi 0, f E) (∫ E in Ioc 0 T, f E) < ε
  rw [dist_eq_norm,hsplit,add_sub_cancel_left]
  exact ((norm_integral_le_integral_norm f).trans (bound T hT x hx t)).trans_lt hsmall

/-- Explicit real-axis representative and its uniform finite-energy
approximation, for every height of the boxed preparation. -/
theorem boxed_spectral_representation (B : Barrier) (q : ℝ) :
    (∀ t : ℝ, (halfLineUnitaryEvolution B q t (boxedState B) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioc 0 B.a)] fun x => spectralWave (B.multiplier q) (x,t)) ∧
    TendstoUniformlyOn (truncatedWave (B.multiplier q)) (spectralWave (B.multiplier q))
      atTop (Icc 0 B.a ×ˢ univ) := by
  refine ⟨?_, uniform_truncation (boxed_uniform_energy B q)⟩
  intro t
  exact (boxed_evolution_eq_green B q t).trans (.of_forall (fun x => B.boxedGreenEvolution_eq q x t))

/-- The normalized cap on its actual ground branch, with the same time- and
space-uniform convergence on the closed well. -/
theorem capped_spectral_representation (B : Barrier) {vc : ℝ} {k : ℝ → ℝ} (g : B.CappedGround vc k) :
    let e := fun q => k q ^ 2
    let h := fun q => rootH vc q (k q)
    ∀ᶠ q in atTop,
      (∀ t : ℝ, (halfLineUnitaryEvolution B q t (cappedVector B vc k q) : ℝ → ℂ)
        =ᵐ[volume.restrict (Ioc 0 B.a)] fun x => spectralWave (B.capMultiplier e h q) (x,t)) ∧
      TendstoUniformlyOn (truncatedWave (B.capMultiplier e h q)) (spectralWave (B.capMultiplier e h q))
        atTop (Icc 0 B.a ×ˢ univ) := by
  intro e h
  filter_upwards [g.mode] with q hq
  have hh : 0 < h q := hq.2.1
  have hr : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0 :=
    hq.2.2.2.2.1
  refine ⟨?_,uniform_truncation (capped_uniform_energy B hh hr)⟩
  intro t
  rw [cappedVector_eq B vc k q hh]
  apply (capped_evolution_eq_green B hh hr t).trans
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=0) (b:=B.a))]
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo 0 B.a) measurableSet_Ioo] with x hx
  exact B.capGreenEvolution_eq (e:=e) (h:=h) (q:=q) (Ioo_subset_Ico_self hx) hh hr t

end ABCFormal.PaperEvolution
