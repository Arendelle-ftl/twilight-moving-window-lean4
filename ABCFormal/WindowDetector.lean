import ABCFormal.WindowBound

/-! Spatially integrated real-time threshold windows. Joint continuity on
the detector and a finite energy rectangle supplies a common bound in time,
allowing the square-norm integral to pass to the large-time limit. -/
noncomputable section
namespace ABCFormal
open Set Filter MeasureTheory Complex Metric
open scoped Topology Interval

private def rect (L : ℝ) := Icc (0:ℝ) L ×ℂ Icc (-L) 0
private def interiorRect (L : ℝ) := Ioo (0:ℝ) L ×ℂ Ioo (-L) 0
private def vert (x s : ℝ) : ℂ := (x:ℂ)+((-s:ℝ):ℂ)*I
private theorem vert_mem {L x s : ℝ} (hx : x∈Icc 0 L) (hs : s∈Icc 0 L) : vert x s∈rect L := by
  change (vert x s).re∈Icc 0 L ∧ (vert x s).im∈Icc (-L) 0
  simpa [vert] using (show x∈Icc 0 L ∧ -s∈Icc (-L) 0 from ⟨hx,neg_le_neg hs.2,neg_nonpos.mpr hs.1⟩)
private theorem real_mem {L x : ℝ} (hx : x∈Icc 0 L) : (x:ℂ)∈rect L := by
  simpa [vert] using vert_mem hx (left_mem_Icc.mpr (hx.1.trans hx.2))
private theorem root_c {L : ℝ} : ContinuousOn rootEnergy (rect L) :=
  fun _ hz => (rootEnergy_regular hz.1.1).continuousWithinAt
private theorem root_d {L : ℝ} : DifferentiableOn ℂ rootEnergy (interiorRect L)  := fun _ hz =>
  (differentiableAt_id.cpow_const (c:=(1/2:ℂ)) (Or.inl hz.1.1)).differentiableWithinAt

private theorem scalar_window {L : ℝ} (hL : 0<L) {A : ℂ→ℂ} (hc : ContinuousOn A (rect L))
    (hd : DifferentiableOn ℂ A (interiorRect L)) :
    Tendsto (fun t : ℝ => t^(3/2:ℝ) • windowFourier A L t) atTop (𝓝 (fourierLead (A 0))) := by
  have hh := fourier_sqrt_endpoint hL hL (hc.div_const (L:ℂ)) (hd.div_const (L:ℂ))
  have hL₀ := Complex.ofReal_ne_zero.mpr hL.ne'
  have he : (L:ℂ)*rootEnergy (-I)*(A 0/L)=rootEnergy (-I)*A 0 := by field_simp [hL₀]
  rw [he] at hh
  apply hh.congr
  intro t
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  field_simp [hL₀]

set_option maxHeartbeats 1000000 in
private theorem family_bound {L J : ℝ} (hL : 0<L) (hJ : 0≤J) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ t : ℝ in atTop, ∀ A : ℂ→ℂ,
      ContinuousOn A (rect L) → DifferentiableOn ℂ A (interiorRect L) →
      (∀ z∈rect L, ‖A z‖≤J) → ‖t^(3/2:ℝ) • windowFourier A L t‖≤K := by
  let W := fun z : ℂ => (1-z/(L:ℂ))*rootEnergy z
  let U := fun s : ℝ => (1-vert 0 s/(L:ℂ))*rootEnergy (-I)
  let V := fun s : ℝ => (Real.sqrt s:ℂ)*I/(L:ℂ)*rootEnergy (vert L s)
  have hW : ContinuousOn W (rect L) := (continuousOn_const.sub (continuousOn_id.div_const _)).mul root_c
  have hWd : DifferentiableOn ℂ W (interiorRect L) := ((differentiableOn_const _).sub (differentiableOn_id.div_const _)).mul root_d
  have hU : Continuous U := by dsimp [U,vert]; fun_prop
  have hV : ContinuousOn V (Icc 0 L) := by
    have hv : Continuous (vert L) := by unfold vert;fun_prop
    exact (((Complex.continuous_ofReal.comp Real.continuous_sqrt).mul continuous_const).div_const _).continuousOn.mul
      (root_c.comp hv.continuousOn (fun _ hs => vert_mem (right_mem_Icc.mpr hL.le) hs))
  obtain ⟨a,ha⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hW
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hU.continuousOn
    (s:=Icc 0 L)
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  let M := max 0 (max a (max b c))*J
  have hM : 0≤M := mul_nonneg (le_max_left ..) hJ
  have hla := (le_max_left a (max b c)).trans (le_max_right 0 _)
  have hlb := ((le_max_left b c).trans (le_max_right a _)).trans (le_max_right 0 _)
  have hlc := ((le_max_right b c).trans (le_max_right a _)).trans (le_max_right 0 _)
  refine ⟨M*(L+Real.sqrt Real.pi),by positivity,?_⟩
  filter_upwards [tapered_uniform_bound hL hL hM] with t ht A hac had hA
  let ρ := fun z : ℂ => W z*A z
  let F := fun s : ℝ => U s*A (vert 0 s)
  let G := fun s : ℝ => V s*A (vert L s)
  have hl {s : ℝ} (hs : s∈Icc 0 L) : vert 0 s∈rect L := vert_mem (left_mem_Icc.mpr hL.le) hs
  have hr {s : ℝ} (hs : s∈Icc 0 L) : vert L s∈rect L := vert_mem (right_mem_Icc.mpr hL.le) hs
  have hh := ht ρ F G (hW.mul hac) (hWd.mul had)
    (fun x hx => by
      have hz := vert_mem hx (right_mem_Icc.mpr hL.le)
      exact (norm_mul ..).le.trans (mul_le_mul ((ha _ hz).trans hla) (hA _ hz) (norm_nonneg _) (le_max_left ..)))
    (fun s hs => ⟨(norm_mul ..).le.trans (mul_le_mul ((hb s hs).trans hlb) (hA _ (hl hs)) (norm_nonneg _) (le_max_left ..)),
      (norm_mul ..).le.trans (mul_le_mul ((hc s hs).trans hlc) (hA _ (hr hs)) (norm_nonneg _) (le_max_left ..))⟩)
    (fun s hs => by simp only [ρ,F,W,U,vert,Complex.ofReal_zero,zero_add,rootEnergy_rotated s hs.1];ring)
    (fun s hs => by
      have he : (Real.sqrt s:ℂ)^2=(s:ℂ) := by exact_mod_cast Real.sq_sqrt hs.1
      simp only [ρ,G,W,V,vert,Complex.ofReal_neg]
      field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
      simp only [←sub_eq_add_neg]
      linear_combination -I*rootEnergy ((L:ℂ)-(s:ℂ)*I)*A ((L:ℂ)-(s:ℂ)*I)*he)
  apply le_of_eq_of_le _ hh
  congr 2
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' := (uIcc_of_le hL.le ▸ hx).1
  have hr' : rootEnergy (x:ℂ)=(Real.sqrt x:ℂ) := by
    rw [rootEnergy,Real.sqrt_eq_rpow,Complex.ofReal_cpow hx'];push_cast;rfl
  simp only [ρ,W,hr']

set_option maxHeartbeats 1000000 in
/-- L² observation of a jointly continuous detector family. The energy
window is a genuine real oscillatory integral with a triangular taper. -/
theorem detector_window_fourier {L R : ℝ} (hL : 0<L) (hR : 0≤R) {A : ℝ→ℂ→ℂ}
    (hc : ContinuousOn (fun z : ℝ × ℂ => A z.1 z.2) (univ ×ˢ (Icc (0:ℝ) L ×ℂ Icc (-L) 0)))
    (hd : ∀ x, DifferentiableOn ℂ (A x) (Ioo (0:ℝ) L ×ℂ Ioo (-L) 0)) :
    Tendsto (fun t : ℝ => Real.sqrt (∫ x in (0:ℝ)..R, ‖t^(3/2:ℝ) • windowFourier (A x) L t‖^2))
      atTop (𝓝 (Real.sqrt (∫ x in (0:ℝ)..R, ‖fourierLead (A x 0)‖^2))) := by
  let D := rect L
  have hC (x : ℝ) : ContinuousOn (A x) D := hc.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun z hz => ⟨mem_univ _,hz⟩)
  obtain ⟨J,hJ⟩ := (isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc)).exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono (subset_univ (Icc 0 R)) Subset.rfl))
  have hJ₀ : 0≤J := (norm_nonneg _).trans (hJ (0,(0:ℂ)) ⟨left_mem_Icc.mpr hR,real_mem (left_mem_Icc.mpr hL.le)⟩)
  obtain ⟨K,hK,hb⟩ := family_bound hL hJ₀
  let y := fun s : ℝ => (Set.projIcc 0 L hL.le s:ℝ)
  have hy : Continuous y := continuous_subtype_val.comp continuous_projIcc
  have hya : Continuous (fun z : ℝ×ℝ => A z.1 (y z.2)) := hc.comp_continuous
    (continuous_fst.prodMk (Complex.continuous_ofReal.comp (hy.comp continuous_snd)))
    (fun z => ⟨mem_univ _,real_mem (Set.projIcc 0 L hL.le z.2).2⟩)
  have hw (t : ℝ) : Continuous (fun x => windowFourier (A x) L t) := by
    let H := fun z : ℝ×ℝ => Complex.exp (-I*(z.2:ℂ)*t)*((1-(z.2:ℂ)/L)*(Real.sqrt z.2:ℂ)*A z.1 (y z.2))
    have hH : Continuous H := by
      unfold H
      apply Continuous.mul
      · fun_prop
      apply Continuous.mul
      · fun_prop
      exact hya
    apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=fun x s => H (x,s)) hH 0 L).congr
    intro x
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' := uIcc_of_le hL.le ▸ hs
    simp only [H,y,Set.projIcc_of_mem (h:=hL.le) hs']
  apply Real.continuous_sqrt.continuousAt.tendsto.comp
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => K^2)
  · refine Eventually.of_forall fun t => ?_
    have hcont : Continuous (fun x : ℝ => ‖t^(3/2:ℝ) • windowFourier (A x) L t‖ ^ 2) :=
      ((continuous_const (y := t^(3/2:ℝ))).smul (hw t)).norm.pow 2
    exact hcont.aestronglyMeasurable
  · filter_upwards [hb] with t ht
    filter_upwards with x hx
    have hx' := Ioc_subset_Icc_self (uIoc_of_le hR ▸ hx)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (ht _ (hC x) (hd x) (fun z hz => hJ (x,z) ⟨hx',hz⟩)) 2
  · exact intervalIntegrable_const
  · filter_upwards with x _
    exact (scalar_window hL (hC x) (hd x)).norm.pow 2

end ABCFormal
