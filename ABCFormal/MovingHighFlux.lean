import ABCFormal.MovingHighVolterra
import ABCFormal.ProfileIdentification
import ABCFormal.ProfilePoleCapModel

/-! Flux lower bound for the exact Jost function uniform in the barrier height. -/
noncomputable section
namespace ABCFormal.MovingHigh
open Set Complex ProfileTransfer ProfileBasis ProfileModel ProfileEndpoint ProfileBox
open scoped ComplexConjugate
private def constHigh (B : Barrier) := 2*Real.exp (2*B.a)*Real.exp (6*B.d)

private theorem columnBounds (B : Barrier) (q : ℝ) {p : ℂ} (hi : |p.im| ≤ 2) (hp : p ≠ 0)
    {x : ℝ} (hx : x∈Icc 0 B.d) :
    ‖(neumann B.finite q).v (p^2) x-I*p*(neumann B.finite q).y (p^2) x‖ ≤
      Real.exp (6*B.d)*(‖p‖+B.K q) ∧
    ‖(dirichlet B.finite q).v (p^2) x-I*p*(dirichlet B.finite q).y (p^2) x‖ ≤
      Real.exp (6*B.d)*(1+B.K q/‖p‖) := by
  constructor
  · simpa [state,(neumann_initial B.finite q (p^2)).1,(neumann_initial B.finite q (p^2)).2] using
      outgoing_compare B q hp hi (state (neumann B.finite q) (p^2)) hx
  · simpa [state,(dirichlet_initial B.finite q (p^2)).1,(dirichlet_initial B.finite q (p^2)).2,
      div_eq_mul_inv,mul_comm] using outgoing_compare B q hp hi (state (dirichlet B.finite q) (p^2)) hx

theorem jost_slope_upper (B : Barrier) (q : ℝ) {p : ℂ} (hi : |p.im| ≤ 2) (hp : p ≠ 0)
    {x : ℝ} (hx : x∈Icc 0 B.d) :
    ‖jost (neumann B.finite q) (dirichlet B.finite q) B.a x p‖ ≤
      constHigh B*(1+B.K q/‖p‖) ∧
    ‖ProfileEndpoint.slope (neumann B.finite q) (dirichlet B.finite q) B.a x p‖ ≤
      constHigh B*(‖p‖+B.K q) := by
  let f := neumann B.finite q
  let g := dirichlet B.finite q
  let J := fun (u : Column (fun t => q^2*B.U t)) => u.v (p^2) x-I*p*u.y (p^2) x
  have H := columnBounds B q hi hp hx
  have Hf : ‖J f‖ ≤ Real.exp (6*B.d)*(‖p‖+B.K q) := H.1
  have Hg : ‖J g‖ ≤ Real.exp (6*B.d)*(1+B.K q/‖p‖) := H.2
  have hIm : |(p*(B.a:ℂ)).im| ≤ 2*B.a := by
    simpa [Complex.mul_im,abs_mul,abs_of_pos B.well_pos] using mul_le_mul_of_nonneg_right hi B.well_pos.le
  have hc := (Twilight.norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr hIm)
  have hs := (Twilight.norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr hIm)
  have hn := norm_pos_iff.mpr hp
  have hK : 0 ≤ B.K q := (positive_monotone B.finite B.nonneg q).2.1 _ (right_mem_Icc.mpr B.width_pos.le)
  have hN : ‖p‖*(1+B.K q/‖p‖)=‖p‖+B.K q := by field_simp
  have hpos := Real.exp_pos (2*B.a)
  have hpos' := Real.exp_pos (6*B.d)
  constructor
  · have hj : jost f g B.a x p=J f*(sin (p*B.a)/p)+J g*cos (p*B.a) := by
      simp only [jost,exitD,exitY,mode_energy,mode_eq hp,cosine_energy,J]; ring
    rw [hj]; apply (norm_add_le ..).trans
    simp only [norm_mul,norm_div]
    have H1 := mul_le_mul Hf (div_le_div_of_nonneg_right hs hn.le)
      (div_nonneg (norm_nonneg _) hn.le) (mul_nonneg hpos'.le (add_nonneg hn.le hK))
    have H2 := mul_le_mul Hg hc (norm_nonneg _) (by positivity : 0≤Real.exp (6*B.d)*(1+B.K q/‖p‖))
    refine (add_le_add H1 H2).trans_eq ?_
    unfold constHigh; field_simp; ring
  · have hj : slope f g B.a x p=p*sin (p*B.a)*J g-cos (p*B.a)*J f := by
      dsimp [ProfileEndpoint.slope,J]; ring
    rw [hj]; apply (norm_sub_le ..).trans
    simp only [norm_mul]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hs hn.le) Hg (norm_nonneg _)
      (mul_nonneg hn.le hpos.le)
    have h2 := mul_le_mul hc Hf (norm_nonneg _) hpos.le
    refine (add_le_add h1 h2).trans_eq ?_
    unfold constHigh; field_simp; ring

private theorem real_flip (B : Barrier) (q t : ℝ) (ht : t ≠ 0) :
    B.jost q (-(t:ℂ))=conj (B.jost q (t:ℂ)) := by
  have hp := Complex.ofReal_ne_zero.mpr ht
  obtain ⟨h1,h2,h3,h4⟩ := ProfilePoleCap.real_columns B.finite q t B.width_pos.le
  simp only [Barrier.jost,jost,neg_sq,exitD,exitY,mode_energy,mode_eq hp,cosine_energy,
    ←Complex.ofReal_mul,←Complex.ofReal_div,←Complex.ofReal_sin,←Complex.ofReal_cos,←h1,←h2,←h3,←h4,
    map_sub,map_mul,map_add,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem jost_flux (B : Barrier) {q t : ℝ} (ht : t ≠ 0) :
    1 ≤ constHigh B*(1+B.K q/|t|)*‖B.jost q (t:ℂ)‖ := by
  have he := slope_wedge (neumann B.finite q) (dirichlet B.finite q)
    B.a B.d (t:ℂ) (B.real_transfer.det q _)
  let F := B.jost q
  let H := ProfileEndpoint.slope (neumann B.finite q) (dirichlet B.finite q) B.a B.d
  change H t * F (-t) - H (-t) * F t = _ at he
  have h := norm_sub_le (H t*F (-t)) (H (-t)*F t)
  rw [he] at h
  have hF : ‖F (-(t:ℂ))‖=‖F t‖ := by rw [show F (-(t:ℂ))=conj (F t) from real_flip B q t ht]; simp
  simp only [norm_mul,Complex.norm_two,Complex.norm_I,mul_one,hF,Complex.norm_real,Real.norm_eq_abs] at h
  have hp := Complex.ofReal_ne_zero.mpr ht
  have h1 := (jost_slope_upper B q (p:=(t:ℂ)) (by simp) hp (right_mem_Icc.mpr B.width_pos.le)).2
  have h2 := (jost_slope_upper B q (p:=-(t:ℂ)) (by simp) (neg_ne_zero.mpr hp) (right_mem_Icc.mpr B.width_pos.le)).2
  change ‖H t‖ ≤ _ at h1
  change ‖H (-t)‖ ≤ _ at h2
  simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs] at h1 h2
  apply le_of_mul_le_mul_right (a:=|t|) _ (abs_pos.mpr ht)
  have heq : constHigh B*(1+B.K q/|t|)*‖F t‖*|t|=constHigh B*(|t|+B.K q)*‖F t‖ := by
    field_simp [abs_ne_zero.mpr ht]
  change 1*|t|≤constHigh B*(1+B.K q/|t|)*‖F t‖*|t|
  rw [heq]
  nlinarith only [h,mul_le_mul_of_nonneg_right h1 (norm_nonneg (F t)),mul_le_mul_of_nonneg_right h2 (norm_nonneg (F t))]

/-- A single height-independent constant controls the entire outer momentum strip
and the exact real-axis flux simultaneously. -/
theorem jost_bounds (B : Barrier) : ∃ C : ℝ, 0<C ∧
    (∀ q : ℝ, ∀ p : ℂ, |p.im|≤2 → p≠0 → ‖B.jost q p‖≤C*(1+B.K q/‖p‖)) ∧
    (∀ q t : ℝ, t≠0 → 1≤C*(1+B.K q/|t|)*‖B.jost q (t:ℂ)‖) :=
  ⟨constHigh B,by dsimp [constHigh];positivity,
    fun q _ hi hp => (jost_slope_upper B q hi hp (right_mem_Icc.mpr B.width_pos.le)).1,
    fun _ _ ht => jost_flux B ht⟩

end ABCFormal.MovingHigh
