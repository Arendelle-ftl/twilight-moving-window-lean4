import ABCFormal.ProfileDetectorDCT

/-! Strong convergence of the rescaled whole-ray Fourier transform in the
physical well. Both the same integrable strip bound and the bounded local
edge amplitude are uniform in the spatial coordinate. -/
noncomputable section
namespace ABCFormal.ProfileDetector
open Set Filter Complex MeasureTheory ProfileTransfer ProfileEndpoint
open scoped Topology Interval

private theorem tail_majorant {R M C : ℝ} (hR : 1≤R) :
    ∃ B : ℝ→ℝ, IntegrableOn B (Ioi 0) ∧ Tendsto B atTop (𝓝 0) ∧
      (∀ x≤R, B x=M) ∧ (∀ x>R, B x=C*x^(-(3/2:ℝ))) := by
  let B := fun (x : ℝ) => if x≤R then M else C*x^(-(3/2:ℝ))
  have hp := zero_lt_one.trans_le hR
  have hi : IntegrableOn B (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hp.le,integrableOn_union]
    constructor
    · exact ((intervalIntegrable_const (μ:=volume) (a:=(0:ℝ)) (b:=R) (c:=M)).1).congr_fun
        (fun x hx => by simp [B,hx.2]) measurableSet_Ioc
    · apply ((integrableOn_Ioi_rpow_of_lt (a:= -(3/2:ℝ)) (by norm_num) hp).const_mul C).congr
      exact (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun x hx => by simp [B,not_le.mpr (show R<x from hx)]
  refine ⟨B,hi,?_,fun x hx => ite_eq_left hx,fun x hx => ite_eq_right (not_le.mpr hx)⟩
  apply (show Tendsto (fun x : ℝ => C*x^(-(3/2:ℝ))) atTop (𝓝 0) by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).const_mul C).congr'
  exact (eventually_gt_atTop R).mono fun x hx => (ite_eq_right (not_le.mpr hx)).symm

private theorem density_joint_continuous {S : Set ℂ} {J D : ℂ → ℂ}
    (hJ : ∀ z ∈ S, ContinuousAt J z) (hD : ∀ z ∈ S, ContinuousAt D z)
    (hne : ∀ z ∈ S, D z ≠ 0) :
    ContinuousOn (fun u : ℝ × ℂ => Square.well 0 u.1 u.2 * J u.2 / ((Real.pi:ℂ) * D u.2))
      (univ ×ˢ S) := by
  have hw : Continuous (fun u : ℝ × ℂ => Square.well 0 u.1 u.2) :=
    (CapWave.well_joint 0).1.comp (continuous_snd.prodMk continuous_fst)
  have hj : ContinuousOn (fun u : ℝ × ℂ => J u.2) (univ ×ˢ S) :=
    fun u hu => ((hJ u.2 hu.2).comp continuous_snd.continuousAt).continuousWithinAt
  have hd : ContinuousOn (fun u : ℝ × ℂ => D u.2) (univ ×ˢ S) :=
    fun u hu => ((hD u.2 hu.2).comp continuous_snd.continuousAt).continuousWithinAt
  have hπ : ContinuousOn (fun _ : ℝ × ℂ => (Real.pi:ℂ)) (univ ×ˢ S) := continuousOn_const
  exact (hw.continuousOn.fun_mul hj).div (hπ.fun_mul hd)
    (fun u hu => mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (hne u.2 hu.2))

set_option maxHeartbeats 900000 in
private theorem strip_majorant {a r X C : ℝ} {ρ : ℝ → ℂ → ℂ}
    (hX : 1 ≤ X)
    (hρ : ContinuousOn (fun u : ℝ × ℂ => ρ u.1 u.2) (univ ×ˢ (Ici 0 ×ℂ Icc (-r) 0)))
    (hhigh : ∀ z ∈ Ici 0 ×ℂ Icc (-r) 0, X ≤ z.re → ∀ x ∈ Icc 0 a,
      ‖ρ x z‖ * (Real.sqrt z.re)^3 ≤ C) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧ Tendsto B atTop (𝓝 0) ∧
      ∀ x ∈ Icc 0 a, ∀ u : ℝ, 0 ≤ u → ∀ y ∈ Icc (-r) 0, ‖ρ x ((u:ℂ)+(y:ℂ)*I)‖ ≤ B u := by
  let S := Ici 0 ×ℂ Icc (-r) 0
  let T := univ (α := ℝ) ×ˢ S
  let Q := Icc (0:ℝ) X ×ℂ Icc (-r) 0
  have hQT : Icc 0 a ×ˢ Q ⊆ T := fun _ hu => ⟨mem_univ _,⟨hu.2.1.1,hu.2.2⟩⟩
  have cQ : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  have compactQ : IsCompact (Icc (0:ℝ) a ×ˢ Q) := isCompact_Icc.prod cQ
  obtain ⟨N,hN⟩ := compactQ.exists_bound_of_continuousOn (hρ.mono hQT)
  obtain ⟨B,hIB,hB0,blo,bhi⟩ := tail_majorant (M:=N) (C:=C) hX
  have bound {x : ℝ} (hx : x∈Icc 0 a) (u : ℝ) (hu : 0≤u) (y : ℝ) (hy : y∈Icc (-r) 0) :
      ‖ρ x ((u:ℂ)+(y:ℂ)*I)‖≤B u := by
    let z := (u:ℂ)+(y:ℂ)*I
    have hre : z.re=u := by simp [z]
    have hIm : z.im=y := by simp [z]
    by_cases h : u≤X
    · rw [blo u h]
      exact hN (x,z) ⟨hx,⟨(show z.re∈Icc 0 X by rw [hre];exact ⟨hu,h⟩),
        (show z.im∈Icc (-r) 0 by rwa [hIm])⟩⟩
    have hp := zero_lt_one.trans_le (hX.trans (not_le.mp h).le)
    have hs : z∈S := ⟨(by simpa only [hre] using hu : 0≤z.re),(by simpa only [hIm] using hy : z.im∈Icc (-r) 0)⟩
    have H' := hhigh z hs (by rw [hre]; exact (not_le.mp h).le) x hx
    have he : (Real.sqrt u)^3=u^(3/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hu];congr 1;norm_num
    rw [bhi u (not_le.mp h),Real.rpow_neg hu,←div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
    simpa only [hre,he] using H'
  exact ⟨B, hIB, hB0, fun _ hx => bound hx⟩

private theorem rotated_bounded {a r : ℝ} {A : ℝ → ℂ → ℂ}
    (hA : ContinuousOn (fun u : ℝ × ℂ => A u.1 u.2) (univ ×ˢ (Ici 0 ×ℂ Icc (-r) 0))) :
    ∃ M : ℝ, ∀ x ∈ Icc 0 a, ∀ s ∈ Icc 0 r,
      ‖rootEnergy (-I)*A x (((-s:ℝ):ℂ)*I)‖ ≤ M := by
  let S := Ici 0 ×ℂ Icc (-r) 0
  let T := univ (α := ℝ) ×ˢ S
  let v := fun s : ℝ => ((-s:ℝ):ℂ)*I
  have cv : Continuous v := (Complex.continuous_ofReal.comp continuous_neg).mul continuous_const
  have mem {s : ℝ} (hs : s∈Icc 0 r) : v s∈S := by
    change 0≤(v s).re ∧ -r≤(v s).im ∧ (v s).im≤0
    simpa [v] using (show 0≤(0:ℝ) ∧ -r≤ -s ∧ -s≤0 from ⟨le_rfl,neg_le_neg hs.2,neg_nonpos.mpr hs.1⟩)
  let F := fun x s => rootEnergy (-I)*A x (v s)
  let W := fun u : ℝ × ℝ => (u.1,v u.2)
  have cW : Continuous W := continuous_fst.prodMk (cv.comp continuous_snd)
  have hW : MapsTo W (Icc 0 a ×ˢ Icc 0 r) T := fun u hu => ⟨mem_univ _,mem hu.2⟩
  have hAW := ContinuousOn.comp' (f:=W) hA cW.continuousOn hW
  have kW : ContinuousOn (fun _ : ℝ × ℝ => rootEnergy (-I)) (Icc 0 a ×ˢ Icc 0 r) := continuousOn_const
  have hcF : ContinuousOn (fun u : ℝ × ℝ => F u.1 u.2) (Icc 0 a ×ˢ Icc 0 r) :=
    kW.fun_mul hAW
  have compactF : IsCompact (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) r) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := compactF.exists_bound_of_continuousOn hcF
  exact ⟨M, fun x hx s hs => hM (x,s) ⟨hx,hs⟩⟩

private theorem root_density_continuous {r : ℝ} {A : ℝ → ℂ → ℂ}
    (hA : ContinuousOn (fun u : ℝ × ℂ => A u.1 u.2) (univ ×ˢ (Ici 0 ×ℂ Icc (-r) 0))) :
    ContinuousOn (fun u : ℝ × ℂ => rootEnergy u.2 * A u.1 u.2) (univ ×ˢ (Ici 0 ×ℂ Icc (-r) 0)) := by
  have hroot : ContinuousOn (fun u : ℝ × ℂ => rootEnergy u.2) (univ ×ˢ (Ici 0 ×ℂ Icc (-r) 0)) :=
    fun u hu => ((rootEnergy_regular hu.2.1).comp continuous_snd.continuousAt).continuousWithinAt
  exact hroot.fun_mul hA

private theorem slice_continuous {S : Set ℂ} {ρ : ℝ → ℂ → ℂ}
    (hj : ContinuousOn (fun u : ℝ × ℂ => ρ u.1 u.2) (univ ×ˢ S)) (x : ℝ) :
    ContinuousOn (ρ x) S := by
  have hp : Continuous (fun z : ℂ => (x,z)) := continuous_const.prodMk continuous_id
  exact hj.comp hp.continuousOn (fun z hz => ⟨mem_univ _,hz⟩)

private theorem root_density_differentiable {r : ℝ} {A : ℂ → ℂ}
    (ha : ∀ z ∈ Ici 0 ×ℂ Icc (-r) 0, AnalyticAt ℂ A z) :
    DifferentiableOn ℂ (fun z => rootEnergy z * A z) (Ioi 0 ×ℂ Ioo (-r) 0) := by
  intro z hz
  have hsz : z ∈ Ici 0 ×ℂ Icc (-r) 0 :=
    ⟨(show 0 < z.re from hz.1).le, hz.2.1.le, hz.2.2.le⟩
  have hroot : DifferentiableAt ℂ rootEnergy z := by
    simpa only [rootEnergy, id_eq, Pi.pow_def] using!
      (differentiableAt_id (x := z)).cpow_const (c := (1/2:ℂ)) (Or.inl hz.1)
  exact (hroot.fun_mul (ha z hsz).differentiableAt).differentiableWithinAt

set_option maxHeartbeats 900000 in
private theorem strip_strong_L2 {a r X C : ℝ} {A : ℝ → ℂ → ℂ}
    (ha : 0 ≤ a) (hr : 0 < r) (hX : 1 ≤ X)
    (haA : ∀ x {z : ℂ}, z ∈ Ici 0 ×ℂ Icc (-r) 0 → AnalyticAt ℂ (A x) z)
    (hA : ContinuousOn (fun u : ℝ × ℂ => A u.1 u.2) (univ ×ˢ (Ici 0 ×ℂ Icc (-r) 0)))
    (hhigh : ∀ z ∈ Ici 0 ×ℂ Icc (-r) 0, X ≤ z.re → ∀ x ∈ Icc 0 a,
      ‖rootEnergy z * A x z‖ * (Real.sqrt z.re)^3 ≤ C)
    (hpoint : ∀ x, Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier
      (fun z => rootEnergy z * A x z) t) atTop (𝓝 (fourierLead (A x 0)))) :
    Tendsto (fun t:ℝ => Real.sqrt (∫ x in (0:ℝ)..a, ‖t^(3/2:ℝ) • fullFourier
      (fun z => rootEnergy z * A x z) t - fourierLead (A x 0)‖^2)) atTop (𝓝 0) := by
  let ρ := fun x z => rootEnergy z * A x z
  let S := Ici 0 ×ℂ Icc (-r) 0
  let T := univ (α := ℝ) ×ˢ S
  have hρ : ContinuousOn (fun u : ℝ × ℂ => ρ u.1 u.2) T := root_density_continuous hA
  have hρc (x : ℝ) : ContinuousOn (ρ x) S := slice_continuous hρ x
  have hρd (x : ℝ) : DifferentiableOn ℂ (ρ x) (Ioi 0 ×ℂ Ioo (-r) 0) :=
    root_density_differentiable (fun _ hz => haA x hz)
  let v := fun s : ℝ => ((-s:ℝ):ℂ)*I
  let F := fun x s => rootEnergy (-I)*A x (v s)
  obtain ⟨M,hM⟩ := rotated_bounded (a := a) hA
  have hf0 (x : ℝ) (s : ℝ) (hs : s∈Icc 0 r) : ρ x (v s)=(Real.sqrt s:ℂ)*F x s := by
    change rootEnergy (((-s:ℝ):ℂ)*I)*A x (v s)=(Real.sqrt s:ℂ)*(rootEnergy (-I)*A x (v s))
    rw [rootEnergy_rotated s hs.1,mul_assoc]
  obtain ⟨B,hIB,hB0,bound⟩ := strip_majorant (a := a) (r := r) (ρ := ρ) hX hρ hhigh
  obtain ⟨K,hK,hfam⟩ := uniform_scaled_bound (M:=max 0 M) hr (le_max_left ..) hIB hB0
  have htall : ∀ᶠ t : ℝ in atTop, ∀ x∈Icc 0 a, ‖t^(3/2:ℝ) • fullFourier (ρ x) t‖≤K := by
    filter_upwards [hfam] with t ht x hx
    exact ht (ρ x) (F x) (hρc x) (hρd x) (fun s hs => (hM x hx s hs).trans (le_max_right ..))
      (hf0 x) (bound x hx)
  exact strong_from_bound ha hr A ρ hA hρ htall hpoint

set_option maxHeartbeats 900000 in
/-- Whole-ray, fixed-profile, strong spatial threshold law, expressed directly
as convergence of the L² norm of the difference to zero. -/
theorem source_strong_L2 {V : ℝ→ℝ} (f g : Column V) {a d : ℝ} (ha : 0≤a) (hd : 0≤d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (hV : FiniteProfile V) (h0 : jost f g a d 0≠0) {J : ℂ→ℂ}
    (han : ∀ z : ℂ, 0≤z.re → AnalyticAt ℂ J z)
    (hh : ∃ P B : ℝ, 0≤B ∧ ∀ p : ℂ, P≤‖p‖ → |p.im|≤1 →
      ‖p‖^3*‖J (p^2)‖≤B) :
    Tendsto (fun t:ℝ => Real.sqrt (∫ x in (0:ℝ)..a, ‖t^(3/2:ℝ) • fullFourier
      (fun z => rootEnergy z*sourceDensity f g a d x J z) t -
      fourierLead (sourceDensity f g a d x J 0)‖^2)) atTop (𝓝 0) := by
  let A := fun x => sourceDensity f g a d x J
  let ρ := fun x z => rootEnergy z*A x z
  obtain ⟨X,C,hX,hC,H⟩ := source_uniform_high f g ha hd hf hg hV a hh
  obtain ⟨D,hD,HP⟩ := axis_strip f g hd hf hg h0 X
  let r := min D 1
  have hr : 0<r := lt_min hD zero_lt_one
  let S := Ici 0 ×ℂ Icc (-r) 0
  have him {z : ℂ} (hz : z∈S) : |z.im|≤r := by rw [abs_of_nonpos hz.2.2];linarith [hz.2.1]
  have nonzero {z : ℂ} (hz : z∈S) : delta f g a d z≠0 := by
    by_cases h : z.re≤X
    · exact HP z ⟨hz.1,h⟩ ((him hz).trans (min_le_left ..))
    exact (H z (not_le.mp h).le ((him hz).trans (min_le_right ..))).1
  have haA (x : ℝ) {z : ℂ} (hz : z∈S) : AnalyticAt ℂ (A x) z :=
    ((Square.well_analytic 0 x z).mul (han z hz.1)).div
      (analyticAt_const.mul (delta_analytic f g a d z)) (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (nonzero hz))
  let T := univ (α:=ℝ) ×ˢ S
  have hA : ContinuousOn (fun u : ℝ × ℂ => A u.1 u.2) T :=
    density_joint_continuous (S := S) (J := J) (D := delta f g a d)
      (fun z hz => (han z hz.1).continuousAt)
      (fun z _ => (delta_analytic f g a d z).continuousAt) (fun _ hz => nonzero hz)
  have hpoint (x : ℝ) : Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier (ρ x) t) atTop
      (𝓝 (fourierLead (A x 0))) := source_full_fourier f g ha hd hf hg hV h0 x han hh
  apply strip_strong_L2 (A := A) (X := X) (C := C) ha hr hX haA hA _ hpoint
  intro z hz hzX x hx
  exact (H z hzX ((him hz).trans (min_le_right ..))).2 x
    (by rw [abs_of_nonneg hx.1]; exact hx.2)


end ABCFormal.ProfileDetector
