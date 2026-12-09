import TwilightExtensions.BanachCauchyRectangle

/-! # Banach Cauchy formula with continuous real-axis boundary values -/

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex
open scoped Topology Interval
namespace Twilight

private theorem boundary_bottom_mem_rectangle {a b c d x : ℝ} (hx : x ∈ uIcc a b) :
    (x : ℂ) + (c : ℂ) * I ∈ (uIcc a b ×ℂ uIcc c d) := by
  rw [mem_reProdIm]
  simpa using (show x ∈ uIcc a b ∧ c ∈ uIcc c d from ⟨hx, left_mem_uIcc⟩)

private theorem boundary_top_mem_rectangle {a b c d x : ℝ} (hx : x ∈ uIcc a b) :
    (x : ℂ) + (d : ℂ) * I ∈ (uIcc a b ×ℂ uIcc c d) := by
  rw [mem_reProdIm]
  simpa using (show x ∈ uIcc a b ∧ d ∈ uIcc c d from ⟨hx, right_mem_uIcc⟩)

private theorem boundary_right_mem_rectangle {a b c d y : ℝ} (hy : y ∈ uIcc c d) :
    (b : ℂ) + (y : ℂ) * I ∈ (uIcc a b ×ℂ uIcc c d) := by
  rw [mem_reProdIm]
  simpa using (show b ∈ uIcc a b ∧ y ∈ uIcc c d from ⟨right_mem_uIcc, hy⟩)

private theorem boundary_left_mem_rectangle {a b c d y : ℝ} (hy : y ∈ uIcc c d) :
    (a : ℂ) + (y : ℂ) * I ∈ (uIcc a b ×ℂ uIcc c d) := by
  rw [mem_reProdIm]
  simpa using (show a ∈ uIcc a b ∧ y ∈ uIcc c d from ⟨left_mem_uIcc, hy⟩)

section Banach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem rectangleIntegrable_of_continuousOn {f : ℂ → E} {a b c d : ℝ}
    (hf : ContinuousOn f (uIcc a b ×ℂ uIcc c d)) :
    RectangleIntegrable f a b c d := by
  constructor
  · exact (hf.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun _ hx => boundary_bottom_mem_rectangle hx)).intervalIntegrable
  · exact (hf.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun _ hx => boundary_top_mem_rectangle hx)).intervalIntegrable
  · exact (hf.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun _ hy => boundary_right_mem_rectangle hy)).intervalIntegrable
  · exact (hf.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun _ hy => boundary_left_mem_rectangle hy)).intervalIntegrable

/-- Cauchy's formula, with its singularity removed by the analytic divided
difference and its winding integral evaluated using the actual rectangle. -/
theorem boundary_rectangle_cauchy {f : ℂ → E} {a b c d : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d)
    (hf : ContinuousOn f (uIcc a b ×ℂ uIcc c d))
    (hfa : ∀ w ∈ (Ioo a b ×ℂ Ioo c d), AnalyticAt ℂ f w) :
    rectangleIntegral (fun w : ℂ => (w - p)⁻¹ • f w) a b c d =
      (2 * (Real.pi : ℂ) * I) • f p := by
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  have hp : p ∈ (uIcc a b ×ℂ uIcc c d) :=
    ⟨by rw [uIcc_of_le hab]; exact ⟨ha.le, hb.le⟩,
      by rw [uIcc_of_le hcd]; exact ⟨hc.le, hd.le⟩⟩
  let P : ℂ → E := fun w => (w - p)⁻¹ • f p
  let G := dslope f p
  have hpint : p ∈ (Ioo a b ×ℂ Ioo c d) := ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
  have hpnhds : (uIcc a b ×ℂ uIcc c d) ∈ 𝓝 p := by
    apply Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hpint)
    intro w hw
    exact ⟨by rw [uIcc_of_le hab]; exact ⟨hw.1.1.le, hw.1.2.le⟩,
      by rw [uIcc_of_le hcd]; exact ⟨hw.2.1.le, hw.2.2.le⟩⟩
  have hGc : ContinuousOn G (uIcc a b ×ℂ uIcc c d) :=
    (continuousOn_dslope hpnhds).2 ⟨hf, (hfa p hpint).differentiableAt⟩
  have hGd : DifferentiableOn ℂ G (Ioo (min a b) (max a b) ×ℂ
      Ioo (min c d) (max c d)) := by
    rw [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd]
    intro w hw
    exact (analyticAt_dslope_of_analyticAt (hfa p hpint) (hfa w hw)).differentiableAt.differentiableWithinAt
  have hbottom (x : ℝ) : (x : ℂ) + (c : ℂ) * I ≠ p := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      I_im, I_re, mul_one, mul_zero, add_zero, zero_add] at hi
    linarith
  have htop (x : ℝ) : (x : ℂ) + (d : ℂ) * I ≠ p := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      I_im, I_re, mul_one, mul_zero, add_zero, zero_add] at hi
    linarith
  have hright (y : ℝ) : (b : ℂ) + (y : ℂ) * I ≠ p := by
    intro he
    have hi := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero] at hi
    linarith
  have hleft (y : ℝ) : (a : ℂ) + (y : ℂ) * I ≠ p := by
    intro he
    have hi := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero] at hi
    linarith
  have hPc {w : ℂ} (hw : w ≠ p) : ContinuousAt P w :=
    ((continuousAt_id.sub_const p).inv₀ (sub_ne_zero.mpr hw)).smul continuousAt_const
  have hPI : RectangleIntegrable P a b c d :=
    rectangleIntegrable_of_edge_continuousAt
      (fun x _ => hPc (hbottom x)) (fun x _ => hPc (htop x))
      (fun y _ => hPc (hright y)) (fun y _ => hPc (hleft y))
  have hsplit {w : ℂ} (hw : w ≠ p) : (w - p)⁻¹ • f w = P w + G w := by
    dsimp only [P, G]
    rw [dslope_of_ne f hw, slope, vsub_eq_sub, smul_sub]
    abel
  calc
    _ = rectangleIntegral (fun w => P w + G w) a b c d :=
      rectangleIntegral_congr (fun x _ => hsplit (hbottom x))
        (fun x _ => hsplit (htop x)) (fun y _ => hsplit (hright y))
        (fun y _ => hsplit (hleft y))
    _ = rectangleIntegral P a b c d + rectangleIntegral G a b c d :=
      rectangleIntegral_add hPI (rectangleIntegrable_of_continuousOn hGc)
    _ = _ := by
      rw [rectangleIntegral_eq_zero_of_continuousOn_of_differentiableOn hGc hGd, add_zero]
      exact principal_part_rectangleIntegral _ ha hb hc hd

end Banach
end Twilight
