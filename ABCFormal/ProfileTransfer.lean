import ABCFormal.AnalyticTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Finite-interval transfer through an arbitrary finite number of jumps.
The value of the potential at an interface is taken from its right side. -/
noncomputable section
namespace ABCFormal.ProfileTransfer
open Set Filter MeasureTheory Complex
open scoped Topology Interval

/-- A finite concatenation of continuous profiles in their spatial coordinate.
Individual continuous pieces may be extended outside their cell arbitrarily. -/
inductive FiniteProfile : (ℝ → ℝ) → Prop
  | smooth {U : ℝ → ℝ} (h : Continuous U) : FiniteProfile U
  | glue {U V : ℝ → ℝ} (b : ℝ) (hU : FiniteProfile U) (hV : Continuous V) :
      FiniteProfile (fun x => if b ≤ x then V x else U x)

theorem FiniteProfile.scale {U : ℝ → ℝ} (h : FiniteProfile U) (r : ℝ) :
    FiniteProfile (fun x => r * U x) := by
  induction h with
  | smooth hc => exact .smooth (continuous_const.mul hc)
  | glue b hU hV ih =>
    simpa only [mul_ite, Pi.mul_apply] using FiniteProfile.glue b ih (continuous_const.mul hV)

theorem FiniteProfile.measurable {U : ℝ → ℝ} (h : FiniteProfile U) : Measurable U := by
  induction h with
  | smooth h => exact h.measurable
  | glue b hU hV ih => exact Measurable.ite measurableSet_Ici hV.measurable ih

theorem FiniteProfile.intervalIntegrable {U : ℝ → ℝ} (h : FiniteProfile U) (a b : ℝ) :
    IntervalIntegrable U volume a b := by
  induction h with
  | smooth h => exact h.intervalIntegrable ..
  | glue s hU hV ih =>
    constructor
    · exact Integrable.piecewise (s:=Ici s) (μ:=volume.restrict (Ioc a b)) measurableSet_Ici.nullMeasurableSet (hV.intervalIntegrable a b).1.integrableOn ih.1.integrableOn
    · exact Integrable.piecewise (s:=Ici s) (μ:=volume.restrict (Ioc b a)) measurableSet_Ici.nullMeasurableSet (hV.intervalIntegrable a b).2.integrableOn ih.2.integrableOn

theorem FiniteProfile.rightContinuous {U : ℝ → ℝ} (h : FiniteProfile U) (x : ℝ) :
    ContinuousWithinAt U (Ici x) x := by
  induction h with
  | smooth h => exact h.continuousAt.continuousWithinAt
  | glue b hU hV ih =>
    by_cases hb : b ≤ x
    · apply hV.continuousAt.continuousWithinAt.congr_of_eventuallyEq
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [hb.trans hy]
      simp [hb]
    · apply ih.congr_of_eventuallyEq
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge hb))] with y hy
      simp [not_le.mpr hy]
      simp [hb]

/-- The two components of one energy-dependent Cauchy column. At every jump
the derivative of the slope is interpreted as the derivative from the right. -/
structure Column (U : ℝ → ℝ) where
  y : ℂ → ℝ → ℂ
  v : ℂ → ℝ → ℂ
  cy : ∀ z, Continuous (y z)
  cv : ∀ z, Continuous (v z)
  dy : ∀ z x, HasDerivWithinAt (y z) (v z x) (Ici x) x
  dv : ∀ z x, HasDerivWithinAt (v z) ((((U x : ℝ) : ℂ)-z) * y z x) (Ici x) x
  ay : ∀ x z, AnalyticAt ℂ (fun w => y w x) z
  av : ∀ x z, AnalyticAt ℂ (fun w => v w x) z

private theorem continuous_column {U : ℝ → ℝ} (hU : Continuous U)
    (r : ℝ) (A B : ℂ → ℂ) (hA : ∀ z, AnalyticAt ℂ A z) (hB : ∀ z, AnalyticAt ℂ B z) :
    ∃ f : Column U, ∀ z, f.y z r = A z ∧ f.v z r = B z := by
  let W := fun t => U (t+r)
  have hc : Continuous W := hU.comp (continuous_id.add continuous_const)
  let P := fun (s : ℂ × ℂ) (z : ℂ) (x : ℝ) => initialTransfer W s z (x-r)
  have hD (s : ℂ × ℂ) (z : ℂ) (x : ℝ) : HasDerivAt (P s z)
      ((P s z x).2, ((U x : ℂ)-z)*(P s z x).1) x := by
    have hh := (initialTransfer_derivative hc s z (x-r)).scomp x ((hasDerivAt_id x).sub_const r)
    simpa [P, W, Function.comp_def] using hh
  have ha (s : ℂ × ℂ) (x : ℝ) (z : ℂ) :
      AnalyticAt ℂ (fun w => P s w x) z := initialTransfer_analytic hc s z _
  let p : ℂ × ℂ := (1,0)
  let s : ℂ × ℂ := (0,1)
  let y := fun z x => A z*(P p z x).1 + B z*(P s z x).1
  let v := fun z x => A z*(P p z x).2 + B z*(P s z x).2
  have d₁ (s : ℂ × ℂ) (z : ℂ) (x : ℝ) : HasDerivAt (fun t => (P s z t).1) (P s z x).2 x :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (hD s z x)
  have d₂ (s : ℂ × ℂ) (z : ℂ) (x : ℝ) : HasDerivAt (fun t => (P s z t).2)
      (((U x:ℂ)-z)*(P s z x).1) x :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (hD s z x)
  have hy (z : ℂ) (x : ℝ) : HasDerivAt (y z) (v z x) x :=
    (((d₁ p z x).const_mul _).add ((d₁ s z x).const_mul _))
  have hv (z : ℂ) (x : ℝ) : HasDerivAt (v z) (((U x:ℂ)-z)*y z x) x :=
    (((d₂ p z x).const_mul _).add ((d₂ s z x).const_mul _)).congr_deriv (by dsimp [y]; ring)
  refine ⟨⟨y,v,fun z => continuous_iff_continuousAt.mpr fun x => (hy z x).continuousAt,
    fun z => continuous_iff_continuousAt.mpr fun x => (hv z x).continuousAt,
    fun z x => (hy z x).hasDerivWithinAt, fun z x => (hv z x).hasDerivWithinAt, ?_, ?_⟩,?_⟩
  · intro x z
    exact ((hA z).mul (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (ha p x z))).add
      ((hB z).mul (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (ha s x z)))
  · intro x z
    exact ((hA z).mul (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (ha p x z))).add
      ((hB z).mul (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (ha s x z)))
  · intro z
    simp [y,v,P,p,s,initialTransfer_zero hc]

def join {α : Type*} (b : ℝ) (f g : ℝ → α) (x : ℝ) := if b ≤ x then g x else f x

private theorem join_cont {α : Type*} [TopologicalSpace α] {b : ℝ} {f g : ℝ → α}
    (hf : Continuous f) (hg : Continuous g) (h : f b = g b) : Continuous (join b f g) :=
  continuous_if_le continuous_const continuous_id hg.continuousOn hf.continuousOn
    (fun x hx => by simpa [← hx] using h.symm)

private theorem join_deriv {b : ℝ} {f g : ℝ → ℂ} {p q : ℂ} (x : ℝ)
    (hf : HasDerivWithinAt f p (Ici x) x) (hg : HasDerivWithinAt g q (Ici x) x) :
    HasDerivWithinAt (join b f g) (if b ≤ x then q else p) (Ici x) x := by
  by_cases hx : b ≤ x
  · rw [ite_eq_left hx]
    apply hg.congr_of_eventuallyEq
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [join,hx.trans hy]
    simp [join,hx]
  · rw [ite_eq_right hx]
    apply hf.congr_of_eventuallyEq
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge hx))] with y hy
    simp [join,not_le.mpr hy]
    simp [join,hx]

def joinColumn {U V : ℝ → ℝ} (b : ℝ) (f : Column U) (g : Column V)
    (hy : ∀ z, f.y z b = g.y z b) (hv : ∀ z, f.v z b = g.v z b) : Column (join b U V) where
  y z := join b (f.y z) (g.y z)
  v z := join b (f.v z) (g.v z)
  cy z := join_cont (f.cy z) (g.cy z) (hy z)
  cv z := join_cont (f.cv z) (g.cv z) (hv z)
  dy z x := join_deriv x (f.dy z x) (g.dy z x)
  dv z x := by
    have H := join_deriv (b:=b) x (f.dv z x) (g.dv z x)
    by_cases hx : b ≤ x <;> simpa [join,hx] using H
  ay x z := by by_cases hx : b ≤ x <;> simp [join,hx,g.ay,f.ay]
  av x z := by by_cases hx : b ≤ x <;> simp [join,hx,g.av,f.av]

/-- Entire-energy Cauchy propagation for a finite-jump barrier, including
complex initial data depending holomorphically on energy. -/
theorem FiniteProfile.column {U : ℝ → ℝ} (h : FiniteProfile U)
    (r : ℝ) (A B : ℂ → ℂ) (hA : ∀ z, AnalyticAt ℂ A z) (hB : ∀ z, AnalyticAt ℂ B z) :
    ∃ f : Column U, ∀ z, f.y z r = A z ∧ f.v z r = B z := by
  induction h generalizing r A B with
  | smooth h => exact continuous_column h r A B hA hB
  | @glue U V b hU hV ih =>
    by_cases hbr : b ≤ r
    · obtain ⟨g,hg⟩ := continuous_column hV r A B hA hB
      obtain ⟨f,hf⟩ := ih b (fun z => g.y z b) (fun z => g.v z b) (g.ay b) (g.av b)
      refine ⟨joinColumn b f g (fun z => (hf z).1) (fun z => (hf z).2),fun z => ?_⟩
      simpa [joinColumn,join,hbr] using hg z
    · obtain ⟨f,hf⟩ := ih r A B hA hB
      obtain ⟨g,hg⟩ := continuous_column hV b (fun z => f.y z b) (fun z => f.v z b)
        (f.ay b) (f.av b)
      refine ⟨joinColumn b f g (fun z => (hg z).1.symm) (fun z => (hg z).2.symm),fun z => ?_⟩
      simpa [joinColumn,join,hbr] using hf z

end ABCFormal.ProfileTransfer
