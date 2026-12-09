import ABCFormal.ProfileCommon
import ABCFormal.ProfileCapGreenAnalytic
import ABCFormal.ProfileActionModel
import ABCFormal.ProfileActionSource

/-! The normalized full capped source in the unwindowed Fourier integral.
No spatial truncation of its exterior exponential or energy cutoff is used. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Set Filter Complex MeasureTheory ProfileTransfer ProfileBasis ProfileCap ProfilePoleCap ProfileEndpoint
open scoped Topology Interval
variable (B : ProfileModel.Barrier)

def capEnergy (e h : ℝ→ℝ) (q : ℝ) (z : ℂ) :=
  sourceOverlap (B.regular q) (B.a+B.d) z (e q) (h q) / (Real.sqrt (B.capMass e h q):ℂ)

def capMultiplier (e h : ℝ→ℝ) (q x : ℝ) :=
  sourceDensity (neumann B.finite q) (dirichlet B.finite q) B.a B.d x (B.capEnergy e h q)

theorem capEnergy_sq (e h : ℝ→ℝ) (q : ℝ) (p : ℂ) :
    B.capEnergy e h q (p^2) = B.capSource e h q p := rfl

theorem cap_tail_is_fourier_norm (e h : ℝ→ℝ) (q : ℝ) :
    Real.sqrt (∫ x : ℝ in (0:ℝ)..B.a, ‖fourierLead (B.capMultiplier e h q x 0)‖^2)
      = B.tailNorm (B.capSource e h) q := by
  have hh := pair (neumann B.finite q) (dirichlet B.finite q) B.a B.d 0
  change B.jost q 0*B.jost q (-0) = _ at hh
  simp only [neg_zero,zero_pow (by decide : (2:ℕ)≠0),B.jost_zero] at hh
  have hs := B.capEnergy_sq e h q 0
  simp only [zero_pow (by decide : (2:ℕ)≠0)] at hs
  simp only [capMultiplier,sourceDensity,Square.well_zero,Square.h,ite_true,hs,←hh,←pow_two]
  rw [threshold_size,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  dsimp [tailNorm,endpointWeight]
  ring

theorem cap_energy_inputs {e h : ℝ→ℝ} {q : ℝ} (hh : 0<h q)
    (hr : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0)
    : (∀ z : ℂ, 0≤z.re → AnalyticAt ℂ (B.capEnergy e h q) z) ∧
      (∃ P C : ℝ, 0≤C ∧ ∀ p : ℂ, P≤‖p‖ → |p.im|≤1 → ‖p‖^3*‖B.capEnergy e h q (p^2)‖≤C) := by
  let b := B.a+B.d
  let T := B.regular q
  let e' : ℂ := e q
  let h' : ℂ := h q
  let N : ℂ := Real.sqrt (B.capMass e h q)
  have hR : T.v e' b = -h'*T.y e' b := by dsimp [T,e',h',b];linear_combination hr
  have hn {z : ℂ} (hz : 0≤z.re) : h'^2+z≠0 := by
    intro h
    have H := congrArg Complex.re h
    simp only [h',← Complex.ofReal_pow,Complex.add_re,Complex.ofReal_re,Complex.zero_re] at H
    linarith [sq_pos_of_pos hh]
  have ha (z : ℂ) (hz : 0≤z.re) : AnalyticAt ℂ (B.capEnergy e h q) z :=
    by
    change AnalyticAt ℂ (fun z => sourceOverlap (B.regular q) (B.a+B.d) z e' (h q) / N) z
    simpa only [Pi.mul_def, N, div_eq_mul_inv] using!
      (B.cap_source_analytic q hR (hn hz)).mul (analyticAt_const (v:=(↑(Real.sqrt (B.capMass e h q)):ℂ)⁻¹))
  refine ⟨ha,?_⟩
  let f := neumann B.finite q
  let g := dirichlet B.finite q
  apply cap_source_high f g B.well_pos.le B.width_pos.le (neumann_initial B.finite q)
    (dirichlet_initial B.finite q) (B.finite.scale (q^2))
    (e:=e') (h:=h') (W:=(h'^2+e')*T.y e' b/N)
  intro z hz
  have H : CommonModes b (fun x => (ProfileWall.potential B.U B.a q x:ℂ))
      z e' (T.y z) (T.v z) (T.y e') (T.v e') :=
    ⟨(T.cy _).continuousOn,(T.cv _).continuousOn,(T.cy _).continuousOn,
      (T.cv _).continuousOn,fun x _ => ⟨(T.dy _ x).mono Ioi_subset_Ici_self,(T.dv _ x).mono Ioi_subset_Ici_self⟩,
      fun x _ => ⟨(T.dy _ x).mono Ioi_subset_Ici_self,(T.dv _ x).mono Ioi_subset_Ici_self⟩,
      (ProfileWall.regular_wall B.finite B.well_pos q z).1,(ProfileWall.regular_wall B.finite B.well_pos q e').1⟩
  have hEq := full_pairing (add_pos B.well_pos B.width_pos).le H hR hz
  have hu : T.y z b=exitY f g B.a B.d z := (ProfileWall.regular_exit B.finite B.a B.width_pos.le q z).1
  have hv : T.v z b=exitD f g B.a B.d z := (ProfileWall.regular_exit B.finite B.a B.width_pos.le q z).2
  change (e'-z)*(h'^2+z)*sourceOverlap T b z e' (h q)=(h'^2+e')*T.y e' b*(h'*T.y z b+T.v z b) at hEq
  change (e'-z)*(h'^2+z)*(sourceOverlap T b z e' (h q)/N)=_
  rw [←hu,←hv]
  linear_combination (norm:=ring) N⁻¹*hEq

theorem cap_full_fourier {e h : ℝ→ℝ} {q : ℝ} (hh : 0<h q)
    (hr : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0)
    (x : ℝ) :
    Tendsto (fun t:ℝ => t^(3/2:ℝ) • fullFourier
      (fun z => rootEnergy z*B.capMultiplier e h q x z) t) atTop
      (𝓝 (fourierLead (B.capMultiplier e h q x 0))) := by
  obtain ⟨ha,hhigh⟩ := B.cap_energy_inputs hh hr
  have hF : B.jost q 0 ≠ 0 := by
    rw [B.jost_zero]; exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  exact source_full_fourier (neumann B.finite q) (dirichlet B.finite q) B.well_pos.le B.width_pos.le
    (neumann_initial B.finite q) (dirichlet_initial B.finite q) (B.finite.scale (q^2)) hF x ha hhigh

/-- For every sufficiently large barrier height, both sides use the full
normalized cap state, the entire real energy ray, and the free well detector. -/
theorem capped_whole_threshold {vc : ℝ} {k : ℝ→ℝ} (hk : B.CappedGround vc k) :
    let e := fun q => (k q)^2
    let h := fun q => rootH vc q (k q)
    ∀ᶠ q in atTop, (∀ x ∈ Ioo 0 B.a, fourierLead (B.capMultiplier e h q x 0)≠0 ∧
      Tendsto (fun t:ℝ => t^(3/2:ℝ) • fullFourier
        (fun z => rootEnergy z*B.capMultiplier e h q x z) t) atTop
        (𝓝 (fourierLead (B.capMultiplier e h q x 0)))) ∧
      Real.sqrt (∫ x : ℝ in (0:ℝ)..B.a, ‖fourierLead (B.capMultiplier e h q x 0)‖^2) =
      B.tailNorm (B.groundSource vc k) q := by
  dsimp only
  let e := fun q => (k q)^2
  let h := fun q => rootH vc q (k q)
  obtain ⟨P,hp⟩ := B.exists_ground_pole
  have he : Tendsto (fun q => (e q:ℂ)) atTop (𝓝 ((ProfileBox.freq B.a:ℂ)^2)) := by
    simpa only [e,Complex.ofReal_pow,Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hk.near.pow 2)
  have H := B.normalized_cap_ratio hp (e:=e) (h:=h) he hk.decay
    (Eventually.of_forall fun q => sq_nonneg _) (hk.mode.mono fun _ hm => hm.2.2.2.2.1)
    (hk.mode.mono fun _ hm => hm.2.2.2.2.2)
  filter_upwards [hk.mode,H.eventually_ne (by norm_num : (1/2:ℝ)≠0)] with q hq hJ
  refine ⟨?_,B.cap_tail_is_fourier_norm e h q⟩
  intro x hx
  refine ⟨(fourierLead_ne_zero_iff _).mpr ?_,B.cap_full_fourier (e:=e) (h:=h) hq.2.1 hq.2.2.2.2.1 x⟩
  have hEn : B.capEnergy e h q 0≠0 := by
    intro hh
    have hs := B.capEnergy_sq e h q 0
    simp only [zero_pow (by decide : (2:ℕ)≠0),hh] at hs
    simp [← hs] at hJ
  have hden := pair (neumann B.finite q) (dirichlet B.finite q) B.a B.d 0
  change B.jost q 0*B.jost q (-0)=_ at hden
  simp only [neg_zero,zero_pow (by decide : (2:ℕ)≠0),B.jost_zero] at hden
  apply div_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) _)
  · apply mul_ne_zero _ hEn
    simpa [Square.well_zero,Square.h] using Complex.ofReal_ne_zero.mpr hx.1.ne'
  · rw [←hden]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne')
      (Complex.ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne')

end ABCFormal.ProfileModel.Barrier
