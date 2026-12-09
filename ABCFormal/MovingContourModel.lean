import ABCFormal.MovingContourResidue
import ABCFormal.ProfileStrongInputs

/-! Full contour decomposition for the boxed and normalized capped
preparations under a geometric one-pole strip condition. The infinite-ray
integrability and the closing-edge limit follow from fixed-parameter
high-frequency bounds, also when the strip contains a resonance. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Set Filter MeasureTheory Complex ProfileEndpoint ProfileTransfer ProfileBasis ProfileBox MovingContour
open scoped Topology Interval
variable (B : Barrier)

theorem energy_density_eq (q x : ℝ) (J : ℂ → ℂ) (z : ℂ) :
    energyNum x J z / B.energyDen q z = rootEnergy z *
      sourceDensity (neumann B.finite q) (dirichlet B.finite q) B.a B.d x J z := by
  simp only [energyNum, energyDen, sourceDensity, div_eq_mul_inv, mul_inv_rev]; ring

def sourceMultiplier (q x : ℝ) (J : ℂ → ℂ) :=
  sourceDensity (neumann B.finite q) (dirichlet B.finite q) B.a B.d x J

def stripSource (q x : ℝ) (J : ℂ → ℂ) (z : ℂ) := rootEnergy z * B.sourceMultiplier q x J z

theorem source_shift {p : ℂ} {q d t : ℝ} (hp : 0 < p.re) (hpE : 0 < (p^2).re)
    (hlo : -d < (p^2).im) (hhi : (p^2).im < 0) (hd : d ≤ 1) (ht : 0 ≤ t)
    (hr : B.wall q p = 0) (hs : deriv (B.wall q) p ≠ 0)
    (honly : ∀ z ∈ (Ici 0 ×ℂ Icc (-d) 0), z ≠ p^2 → B.energyDen q z ≠ 0)
    {J : ℂ → ℂ} (hJ : ∀ z : ℂ, 0≤z.re → AnalyticAt ℂ J z)
    (hhigh : ∃ P C : ℝ, 0≤C ∧ ∀ p : ℂ, P≤‖p‖ → |p.im|≤1 → ‖p‖^3*‖J (p^2)‖≤C)
    (x : ℝ) :
    fullFourier (B.stripSource q x J) t = exp (-I*p^2*t) *
      (factor p (B.spatialSlope q p) (deriv (B.wall q) p) * mode p x * J (p^2)) -
      I * finiteThreshold (fun s : ℝ => rootEnergy (-I)*B.sourceMultiplier q x J (((-s:ℝ):ℂ)*I)) d t +
      horizontal (B.stripSource q x J) d t := by
  let D := B.energyDen q
  let N := energyNum x J
  let ρ := B.stripSource q x J
  have hρ : (fun z => N z / D z) = ρ := funext (B.energy_density_eq q x J)
  have hD (z : ℂ) : AnalyticAt ℂ D z := delta_analytic _ _ _ _ _
  have hden := B.energy_pole q hp hr hs
  have hd0 := (hlo.trans hhi).le
  have hNc : ContinuousOn N (Ici 0 ×ℂ Icc (-d) 0) := fun z hz =>
    (((rootEnergy_regular hz.1).mul (Square.well_analytic 0 x z).continuousAt).mul
      (hJ z hz.1).continuousAt).div_const _ |>.continuousWithinAt
  have hNa (z : ℂ) (hz : z ∈ (Ioi 0 ×ℂ Ioo (-d) 0)) : AnalyticAt ℂ N z :=
    ((((analyticAt_id.cpow analyticAt_const (Or.inl hz.1)).mul (Square.well_analytic 0 x z)).mul
      (hJ z hz.1.le)).mul analyticAt_const : AnalyticAt ℂ (fun w : ℂ =>
        w ^ (1/2:ℂ) * Square.well 0 x w * J w * (Real.pi:ℂ)⁻¹) z)
  obtain ⟨X,C,hX,hC,H⟩ := source_uniform_high (neumann B.finite q) (dirichlet B.finite q)
    B.well_pos.le B.width_pos.le (neumann_initial B.finite q) (dirichlet_initial B.finite q)
    (B.finite.scale (q^2)) |x| hhigh
  have high (u y : ℝ) (hu : X ≤ u) (hy : y ∈ Icc (-d) 0) : ‖ρ (pt u y)‖ ≤ C*u^(-(3/2:ℝ)) := by
    have hu0 := (zero_lt_one.trans_le hX).trans_le hu
    have hi : |(pt u y).im| ≤ 1 := by rw [im_pt,abs_of_nonpos hy.2]; linarith [hy.1]
    have hb := (H (pt u y) (by simpa using hu) hi).2 x le_rfl
    change ‖ρ (pt u y)‖ * (Real.sqrt (pt u y).re)^3 ≤ C at hb
    have he : (Real.sqrt u)^3=u^(3/2:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hu0.le]; congr 1; norm_num
    rw [re_pt,he] at hb
    rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)).mpr hb
  have int (y : ℝ) (hy : y ∈ Icc (-d) 0) (hne : y ≠ (p^2).im) :
      IntegrableOn (fun u : ℝ => N (pt u y) / D (pt u y)) (Ioi 0) := by
    have hu := zero_lt_one.trans_le hX
    have hc : Continuous (fun u : ℝ => pt u y) := Complex.continuous_ofReal.add continuous_const
    have hcρ : ContinuousOn (fun u : ℝ => N (pt u y) / D (pt u y)) (Ici 0) := by
      apply (hNc.comp hc.continuousOn (fun u hu => ⟨by simpa using hu, by simpa using hy⟩)).div
        (fun u _ => ((hD _).continuousAt.comp hc.continuousAt).continuousWithinAt)
      intro u hu; apply honly _ ⟨by simpa using hu, by simpa using hy⟩
      intro he; exact hne (by simpa only [im_pt] using congrArg Complex.im he)
    rw [← Ioc_union_Ioi_eq_Ioi hu.le, integrableOn_union]
    have hsmall : Icc 0 X ⊆ Ici (0 : ℝ) := fun _ h => h.1
    refine ⟨(hcρ.mono hsmall).integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
    apply ((integrableOn_Ioi_rpow_of_lt (a:= -(3/2:ℝ)) (by norm_num) hu).const_mul C).mono'
      ((hcρ.mono (fun _ h => hu.le.trans (le_of_lt h))).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    simpa only [← congrFun hρ (pt u y)] using high u y hu.le hy
  have he := shift hpE hlo hhi ht hNc hNa hD hden.1 hden.2.1 honly
    (int 0 ⟨hd0,le_rfl⟩ hhi.ne') (int (-d) ⟨le_rfl,hd0⟩ hlo.ne)
    (B:=fun u : ℝ => C*u^(-(3/2:ℝ)))
    (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).const_mul C)
    ((eventually_ge_atTop X).mono (fun u hu y hy => (congrFun hρ _).symm ▸ high u y hu hy))
  dsimp only at he
  rw [hρ,hden.2.2] at he
  rw [he, vertical_threshold (by linarith : 0≤d)]
  intro s hs
  change rootEnergy _ * _ = _ * (rootEnergy (-I) * _)
  rw [rootEnergy_rotated s hs.1]; ring

theorem boxed_shift {p : ℂ} {q d t : ℝ} (hp : 0 < p.re) (hpE : 0 < (p^2).re)
    (hlo : -d < (p^2).im) (hhi : (p^2).im < 0) (hd : d ≤ 1) (ht : 0 ≤ t)
    (hr : B.wall q p = 0) (hs : deriv (B.wall q) p ≠ 0)
    (honly : ∀ z ∈ (Ici 0 ×ℂ Icc (-d) 0), z ≠ p^2 → B.energyDen q z ≠ 0) (x : ℝ) :
    B.boxedGreenEvolution q x t = exp (-I*p^2*t) *
      (factor p (B.spatialSlope q p) (deriv (B.wall q) p) * mode p x * B.boxedSource q p) -
      I * finiteThreshold (fun s : ℝ => rootEnergy (-I)*B.multiplier q x (((-s:ℝ):ℂ)*I)) d t +
      horizontal (fun z => rootEnergy z*B.multiplier q x z) d t := by
  rw [B.boxedGreenEvolution_eq]
  have hρ : B.stripSource q x (projection B.a) = fun z => rootEnergy z*B.multiplier q x z := rfl
  have hA : B.sourceMultiplier q x (projection B.a) = B.multiplier q x := rfl
  have he := B.source_shift hp hpE hlo hhi hd ht hr hs honly
    (J:=projection B.a) (fun z _ => projection_analytic B.well_pos.le z) B.boxed_energy_high x
  rw [hρ, hA, projection_sq] at he
  exact he

theorem cap_shift {e h : ℝ → ℝ} {p : ℂ} {q d t x : ℝ} (hx : x ∈ Ico 0 B.a)
    (hh : 0 < h q) (hR : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0)
    (hp : 0 < p.re) (hpE : 0 < (p^2).re) (hlo : -d < (p^2).im) (hhi : (p^2).im < 0)
    (hd : d ≤ 1) (ht : 0 ≤ t) (hr : B.wall q p = 0) (hs : deriv (B.wall q) p ≠ 0)
    (honly : ∀ z ∈ (Ici 0 ×ℂ Icc (-d) 0), z ≠ p^2 → B.energyDen q z ≠ 0) :
    B.capGreenEvolution e h q x t = exp (-I*p^2*t) *
      (factor p (B.spatialSlope q p) (deriv (B.wall q) p) * mode p x * B.capSource e h q p) -
      I * finiteThreshold (fun s : ℝ => rootEnergy (-I)*B.capMultiplier e h q x (((-s:ℝ):ℂ)*I)) d t +
      horizontal (fun z => rootEnergy z*B.capMultiplier e h q x z) d t := by
  rw [B.capGreenEvolution_eq hx hh hR]
  obtain ⟨ha,hb⟩ := B.cap_energy_inputs hh hR
  exact B.source_shift hp hpE hlo hhi hd ht hr hs honly ha hb x

end ABCFormal.ProfileModel.Barrier
