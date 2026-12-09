import ABCFormal.PaperMeasurableResolvent

/-! Exponential off-diagonal decay on the physical sheet for arbitrary
signed bounded compact potentials. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Complex MeasureTheory Set Filter Twilight MovingGreen
open scoped Topology

private theorem jost_growth {V : ℝ → ℝ} (loc : LocallyIntegrable V volume) {b : ℝ}
    (ext : ∀ x, b<x → V x=0) (p : ℂ) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 0≤x →
      ‖(jost (continuous_primitive loc) p b).y x‖ ≤ C*Real.exp (-p.im*x) := by
  let j := jost (continuous_primitive loc) p b
  have cj : Continuous j.y := continuous_iff_continuousAt.mpr fun x => (j.dy x).continuousAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 b)
    ((cj.norm.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      : ContinuousOn (fun x => ‖j.y x‖*Real.exp (p.im*x)) (Icc 0 b))
  let C := max M (Real.exp (p.im*b))
  refine ⟨C,(Real.exp_pos _).trans_le (le_max_right ..),fun x hx => ?_⟩
  by_cases ho : b≤x
  · rw [jost_exterior loc ext p ho,Complex.norm_exp]
    have he : (I*p*((x-b:ℝ):ℂ)).re = -p.im*x+p.im*b := by simp [Complex.mul_re];ring
    rw [he,Real.exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le
  · change ‖j.y x‖ ≤ C*Real.exp (-p.im*x)
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
    exact (by simpa using hM x ⟨hx,(lt_of_not_ge ho).le⟩ : ‖j.y x‖*Real.exp (p.im*x) ≤ M)
      |>.trans (le_max_left ..)

private theorem regular_two_waves {Q : ℝ → ℝ} (hQ : Continuous Q) (b : ℝ) (p : ℂ) (x : ℝ) :
    let s := column hQ (p^2) (0,1)
    let j := jost hQ p b
    let m := jost hQ (-p) b
    m.y 0*j.y x - j.y 0*m.y x = (2*I*p)*s.y x := by
  let n := column hQ (p^2) (1,0)
  let s := column hQ (p^2) (0,1)
  have det := column_det hQ (p^2) b
  have flux := PaperGreenAlgebra.flux det p
  have hp := (jost_data hQ p b).2.2
  have hm := (jost_data hQ (-p) b).2.2
  dsimp only
  rw [hp,hm]
  simp only [jost,State.combine,State.slope,column,neg_sq] at flux ⊢
  linear_combination (transfer Q (p^2) (0,1) x).1*flux

theorem kernel_exponential_bound {V : ℝ → ℝ} (loc : LocallyIntegrable V volume) {b : ℝ}
    (ext : ∀ x, b<x → V x=0) {p : ℂ} (hp : 0<p.im)
    (hF : (jost (continuous_primitive loc) p b).y 0 ≠ 0) :
    ∃ C : ℝ, 0<C ∧ ∀ x y : ℝ, 0≤x → 0≤y →
      ‖kernel (continuous_primitive loc) b p x y‖ ≤ C*Real.exp (-p.im*|x-y|) := by
  let hQ := continuous_primitive loc
  let s := column hQ (p^2) (0,1)
  let j := jost hQ p b
  let m := jost hQ (-p) b
  obtain ⟨A,hA,hj⟩ := jost_growth loc ext p
  obtain ⟨D,hD,hm⟩ := jost_growth loc ext (-p)
  have hn : p ≠ 0 := fun e => by simp [e] at hp
  have hden : (2*I*p:ℂ)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hn
  let S := (‖m.y 0‖*A+‖j.y 0‖*D)/‖2*I*p‖
  have hS : 0≤S := by dsimp [S];positivity
  have sh (x : ℝ) (hx : 0≤x) : ‖s.y x‖ ≤ S*Real.exp (p.im*x) := by
    have H := regular_two_waves hQ b p x
    have he : s.y x=(m.y 0*j.y x-j.y 0*m.y x)/(2*I*p) := by
      apply (eq_div_iff hden).2
      exact (mul_comm _ _).trans H.symm
    rw [he,norm_div]
    have hjx : ‖j.y x‖ ≤ A*Real.exp (p.im*x) :=
      (hj x hx).trans <| mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) hx)) hA.le
    have hmx : ‖m.y x‖ ≤ D*Real.exp (p.im*x) := by simpa using hm x hx
    have hsum := (norm_sub_le (m.y 0*j.y x) (j.y 0*m.y x)).trans (by
      simpa only [norm_mul] using add_le_add
        (mul_le_mul_of_nonneg_left hjx (norm_nonneg _)) (mul_le_mul_of_nonneg_left hmx (norm_nonneg _)))
    apply (div_le_div_of_nonneg_right hsum (norm_nonneg _)).trans_eq
    dsimp only [S];ring
  let C := S*A/‖j.y 0‖
  refine ⟨C+1,by dsimp [C];positivity,fun x y hx hy => ?_⟩
  change ‖s.y (min x y)*j.y (max x y)/j.y 0‖ ≤ _
  rw [norm_div,norm_mul]
  have H := mul_le_mul (sh _ (le_min hx hy)) (hj (max x y) (hx.trans (le_max_left x y)))
    (norm_nonneg _) (mul_nonneg hS (Real.exp_pos _).le)
  have he : Real.exp (p.im*min x y)*Real.exp (-p.im*max x y) = Real.exp (-p.im*|x-y|) := by
    rw [← Real.exp_add,←max_sub_min_eq_abs, max_comm y x, min_comm y x]; congr 1;ring
  apply (div_le_div_of_nonneg_right H (norm_nonneg _)).trans
  calc
    _ = C*Real.exp (-p.im*|x-y|) := by dsimp [C]; rw [←he];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end ABCFormal.PaperMeasurableTransfer
