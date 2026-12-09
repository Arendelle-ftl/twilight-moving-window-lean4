import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positivity of the regular zero-energy Dirichlet solution. Right derivatives
permit jumps of the potential, taking its right-hand value at an interface. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ABCFormal

/-- Boundary data and differential equation for the real regular half-line
solution at energy zero in dimensionless units. -/
structure DirichletZeroSolution (V u v : ℝ → ℝ) : Prop where
  u_cont : ContinuousOn u (Ici 0)
  v_cont : ContinuousOn v (Ici 0)
  u_zero : u 0 = 0
  v_zero : v 0 = 1
  u_right : ∀ x, 0 ≤ x → HasDerivWithinAt u (v x) (Ici x) x
  v_right : ∀ x, 0 ≤ x → HasDerivWithinAt v (V x * u x) (Ici x) x

private theorem monotoneOn_Ici_of_right_deriv {a : ℝ} {f df : ℝ → ℝ}
    (hc : ContinuousOn f (Ici a))
    (hd : ∀ x, a ≤ x → HasDerivWithinAt f (df x) (Ici x) x)
    (hp : ∀ x, a ≤ x → 0 ≤ df x) : MonotoneOn f (Ici a) := by
  intro x hx y _ hxy
  apply image_le_of_deriv_right_le_deriv_boundary (f := fun _ => f x)
      (f' := fun _ => 0) (a := x) (b := y)
      continuousOn_const (fun z _ => hasDerivWithinAt_const ..) (le_refl _)
      (hc.mono (fun _ hz => le_trans hx hz.1))
      (fun z hz => hd z (le_trans hx hz.1))
      (fun z hz => hp z (le_trans hx hz.1)) (right_mem_Icc.mpr hxy)

namespace DirichletZeroSolution

/-- The derivative of the product is `v² + V u²`. It starts positive at
the endpoint. A later zero would force the product to vanish on the
intervening interval, contradicting the endpoint derivative. -/
theorem product_pos {V u v : ℝ → ℝ} (h : DirichletZeroSolution V u v)
    (hV : ∀ x, 0 ≤ x → 0 ≤ V x) {y : ℝ} (hy : 0 < y) : 0 < u y * v y := by
  let g : ℝ → ℝ := fun x => u x * v x
  let dg : ℝ → ℝ := fun x => v x * v x + u x * (V x * u x)
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt g (dg x) (Ici x) x :=
    (h.u_right x hx).mul (h.v_right x hx)
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_Ici_of_right_deriv (h.u_cont.mul h.v_cont) hd
    intro x hx
    dsimp [dg]
    nlinarith [mul_nonneg (hV x hx) (sq_nonneg (u x)), sq_nonneg (v x)]
  have hg0 : g 0 = 0 := by simp [g, h.u_zero]
  change 0 < g y
  by_contra! hle
  have hmem : (0 : ℝ) ∈ Icc 0 y := ⟨le_rfl, hy.le⟩
  have heq (z : ℝ) (hz : z ∈ Icc 0 y) : g z = 0 := le_antisymm
    (le_trans (hmono hz.1 hy.le hz.2) hle)
    (hg0 ▸ hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ)) : (0 : ℝ) ∈ Ici 0) hz.1 hz.1)
  have hconst : HasDerivWithinAt g 0 (Icc 0 y) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 y) (0 : ℝ)).congr_of_mem heq hmem
  have hreal := (hd 0 le_rfl).mono (show Icc 0 y ⊆ Ici 0 from fun _ hz => hz.1)
  have hun := uniqueDiffOn_Icc hy 0 hmem
  have haa := hconst.derivWithin hun
  have hbb := hreal.derivWithin hun
  have hh : dg 0 = 0 := hbb.symm.trans haa
  simp [dg, h.u_zero, h.v_zero] at hh

/-- Regular Dirichlet data and a nonnegative potential imply global
comparison with the free zero-energy solution. -/
theorem lower_bounds {V u v : ℝ → ℝ} (h : DirichletZeroSolution V u v)
    (hV : ∀ x, 0 ≤ x → 0 ≤ V x) :
    ∀ x, 0 ≤ x → x ≤ u x ∧ 1 ≤ v x := by
  have hposv (x : ℝ) (hx : 0 ≤ x) : 0 < v x := by
    by_contra! hbad
    have hIVT := intermediate_value_Icc' hx (h.v_cont.mono Icc_subset_Ici_self)
    obtain ⟨z, hz, hvz⟩ := hIVT
      (show (0 : ℝ) ∈ Icc (v x) (v 0) from ⟨hbad, by simp [h.v_zero]⟩)
    have hzne : z ≠ 0 := by
      rintro rfl
      simp [h.v_zero] at hvz
    have hpos := h.product_pos hV (lt_of_le_of_ne hz.1 (Ne.symm hzne))
    simp [hvz] at hpos
  have hnnu (x : ℝ) (hx : 0 ≤ x) : 0 ≤ u x := by
    rcases eq_or_lt_of_le hx with hx0 | hxpos
    · simp [← hx0, h.u_zero]
    · exact (mul_pos_iff_of_pos_right (hposv x hx)).mp (h.product_pos hV hxpos) |>.le
  have hvmono := monotoneOn_Ici_of_right_deriv h.v_cont h.v_right
    (fun x hx => mul_nonneg (hV x hx) (hnnu x hx))
  have hvbound (x : ℝ) (hx : 0 ≤ x) : 1 ≤ v x :=
    h.v_zero ▸ hvmono (Set.mem_Ici.mpr (le_refl (0 : ℝ)) : (0 : ℝ) ∈ Ici 0) hx hx
  have humono : MonotoneOn (fun x => u x - x) (Ici 0) :=
    monotoneOn_Ici_of_right_deriv (h.u_cont.sub continuousOn_id)
      (fun x hx => (h.u_right x hx).sub (hasDerivWithinAt_id x (Ici x)))
      (fun x hx => sub_nonneg.mpr (hvbound x hx))
  intro x hx
  have hu := humono (Set.mem_Ici.mpr (le_refl (0 : ℝ)) : (0 : ℝ) ∈ Ici 0) hx hx
  exact ⟨by simpa [h.u_zero, sub_nonneg] using hu, hvbound x hx⟩

end DirichletZeroSolution

end ABCFormal
