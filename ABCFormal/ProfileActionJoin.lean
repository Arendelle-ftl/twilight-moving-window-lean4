import ABCFormal.ProfileAction
import ABCFormal.ProfileTransfer
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Logarithmic transfer action across finitely many discontinuities. -/
noncomputable section
namespace ABCFormal.ProfileAction
open Real Set Filter MeasureTheory ProfileTransfer
open scoped Interval Topology

/-- Pointwise local equations and the positive invariant cone, on a cell or a
concatenation of cells. The coefficient's endpoint values play no role. -/
structure PositiveFlow (U : ℝ → ℝ) (y v : ℝ → ℝ → ℝ) (a b : ℝ) : Prop where
  nonneg : ∀ x∈Ioo a b, 0≤U x
  cont : ∀ q>0, ContinuousOn (y q) (Icc a b) ∧ ContinuousOn (v q) (Icc a b)
  cone : ∀ q>0, ∀ x∈Icc a b, 0<y q x ∧ 0≤v q x
  ode : ∀ q>0, ∀ x∈Ioo a b, HasDerivWithinAt (y q) (v q x) (Ici x) x ∧
    HasDerivWithinAt (v q) (q^2*U x*y q x) (Ici x) x

private theorem PositiveFlow.subcell {U V : ℝ→ℝ} {y v : ℝ→ℝ→ℝ} {a b l r : ℝ}
    (H : PositiveFlow U y v a b) (hal : a≤l) (hrb : r≤b) (heq : EqOn U V (Ioo l r)) :
    PositiveFlow V y v l r := by
  have hclosed : Icc l r ⊆ Icc a b := Icc_subset_Icc hal hrb
  have hopen : Ioo l r ⊆ Ioo a b := Ioo_subset_Ioo hal hrb
  exact ⟨fun x hx => heq hx ▸ H.nonneg x (hopen hx),
    fun q hq => ⟨((H.cont q hq).1).mono hclosed,((H.cont q hq).2).mono hclosed⟩,
    fun q hq x hx => H.cone q hq x (hclosed hx),
    fun q hq x hx => by rw [← heq hx]; exact H.ode q hq x (hopen hx)⟩

private theorem integral_sqrt_congr {U V : ℝ→ℝ} {a b : ℝ} (hab : a≤b)
    (heq : EqOn U V (Ioo a b)) :
    (∫ x in a..b, sqrt (U x)) = ∫ x in a..b, sqrt (V x) := by
  apply intervalIntegral.integral_congr_ae
  have hh : ∀ᵐ x : ℝ ∂volume, x≠b := by simp [ae_iff]
  filter_upwards [hh] with x hx hxab
  rw [uIoc_of_le hab] at hxab
  rw [heq ⟨hxab.1,lt_of_le_of_ne hxab.2 hx⟩]

private theorem sqrt_profile {U : ℝ→ℝ} (H : FiniteProfile U) :
    FiniteProfile (fun x => sqrt (U x)) := by
  induction H with
  | smooth hu => exact .smooth (continuous_sqrt.comp hu)
  | @glue U V c _ hv ih =>
    convert FiniteProfile.glue c ih (continuous_sqrt.comp hv) using 1
    funext x
    by_cases hx : c≤x <;> simp [hx]

private theorem smooth_flow_limit {a b : ℝ} (hab : a≤b) {U : ℝ→ℝ} (hc : Continuous U)
    {y v : ℝ→ℝ→ℝ} (H : PositiveFlow U y v a b) :
    Tendsto (fun q => (logState y v q b-logState y v q a)/q) atTop
      (𝓝 (∫ x in a..b, sqrt (U x))) := by
  apply cell_limit hab (continuous_sqrt.comp hc).continuousOn
    (fun x _ => sqrt_nonneg (U x)) H.cont H.cone
  intro q hq x hx
  simpa only [Function.comp_apply,sq_sqrt (H.nonneg x hx)] using H.ode q hq x hx

/-- Fixed-profile action for every finite concatenation of continuous layers.
The height multiplier is q², and the original profile can vanish in the cell. -/
theorem finiteProfile_limit {U : ℝ → ℝ} (hU : FiniteProfile U)
    {a b : ℝ} (hab : a≤b) {y v : ℝ → ℝ → ℝ} (H : PositiveFlow U y v a b) :
    Tendsto (fun q => (logState y v q b-logState y v q a)/q) atTop
      (𝓝 (∫ x in a..b, sqrt (U x))) := by
  induction hU generalizing a b with
  | smooth hc => exact smooth_flow_limit hab hc H
  | @glue U V s hU hV ih =>
    let W := fun x => if s≤x then V x else U x
    have left {l r : ℝ} (hr : r≤s) : EqOn W U (Ioo l r) := fun x hx =>
      ite_eq_right (not_le.mpr (hx.2.trans_le hr))
    have right {l r : ℝ} (hl : s≤l) : EqOn W V (Ioo l r) := fun x hx =>
      ite_eq_left (hl.trans hx.1.le)
    by_cases hc : b≤s
    · rw [integral_sqrt_congr hab (left hc)]
      exact ih hab (H.subcell le_rfl le_rfl (left hc))
    by_cases ha : s≤a
    · rw [integral_sqrt_congr hab (right ha)]
      exact smooth_flow_limit hab hV (H.subcell le_rfl le_rfl (right ha))
    have has := le_of_lt (lt_of_not_ge ha)
    have hsb := le_of_lt (lt_of_not_ge hc)
    have h1 := ih has (H.subcell le_rfl hsb (left le_rfl))
    have h2 := smooth_flow_limit hsb hV (H.subcell has le_rfl (right le_rfl))
    have hreg := sqrt_profile (FiniteProfile.glue s hU hV)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hreg.intervalIntegrable a s)
      (hreg.intervalIntegrable s b), integral_sqrt_congr has (left le_rfl),
      integral_sqrt_congr hsb (right le_rfl)]
    exact (h1.add h2).congr (fun q => by ring)

end ABCFormal.ProfileAction
