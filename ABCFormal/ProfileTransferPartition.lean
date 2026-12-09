import ABCFormal.ProfileTransfer
import Mathlib.Topology.Order.ProjIcc

/-! Translation of piecewise continuity on closed cells, with arbitrary
point values at interfaces, to the right-continuous transfer representative. -/
noncomputable section
namespace ABCFormal.ProfileTransfer
open Set Filter MeasureTheory
open scoped Interval Topology

private theorem partition_order {x : ℕ→ℝ} {N : ℕ} (step : ∀ j<N, x j<x (j+1)) :
    ∀ i j : ℕ, i≤j → j≤N → x i≤x j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ k hik ih =>
    exact fun hk => (ih (by omega)).trans (step k (by omega)).le

/-- Glue the constant-endpoint extensions of the closed cells. At each
interior knot the representative takes the value of the layer to its right. -/
theorem finiteProfile_of_closed_cells (N : ℕ) (x : ℕ→ℝ) (piece : ℕ→ℝ→ℝ)
    (step : ∀ j<N, x j<x (j+1))
    (cont : ∀ j<N, ContinuousOn (piece j) (Icc (x j) (x (j+1)))) :
    ∃ V : ℝ→ℝ, FiniteProfile V ∧
      (∀ j<N, EqOn V (piece j) (Ico (x j) (x (j+1)))) ∧
      (∀ j, N=j+1 → V (x N)=piece j (x N)) := by
  induction N with
  | zero =>
    exact ⟨fun _ => 0, .smooth continuous_const, fun _ hj => by omega, fun _ hj => by omega⟩
  | succ n ih =>
    obtain ⟨W,hW,hw,_⟩ := ih (fun j hj => step j (by omega)) (fun j hj => cont j (by omega))
    let h := (step n (by omega)).le
    let F : ℝ→ℝ := IccExtend h (fun t => piece n t)
    have cF : Continuous F := (continuousOn_iff_continuous_domRestrict.mp (cont n (by omega))).Icc_extend'
    have hF {t : ℝ} (ht : t∈Icc (x n) (x (n+1))) : F t=piece n t :=
      IccExtend_of_mem h _ ht
    refine ⟨fun t => if x n≤t then F t else W t, .glue (x n) hW cF,?_,?_⟩
    · intro j hj t ht
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|rfl
      · have ht' := ht.2.trans_le (partition_order step (j+1) n (by omega) (by omega))
        simpa [not_le.mpr ht'] using hw j hj' ht
      · simpa [ht.1] using hF ⟨ht.1,ht.2.le⟩
    · intro j hj
      have hnj : n=j := by omega
      subst j
      simp [h,hF ⟨h,le_rfl⟩]

/-- Spatial and action integrals accept arbitrary values at partition knots.
The produced right-continuous representative agrees with the supplied
potential almost everywhere on the barrier. No smoothness is demanded of a
globally chosen extension of the original potential. -/
theorem representative_of_piecewise_continuous (U : ℝ→ℝ) (N : ℕ) (x : ℕ→ℝ) (piece : ℕ→ℝ→ℝ)
    (step : ∀ j<N, x j<x (j+1))
    (cont : ∀ j<N, ContinuousOn (piece j) (Icc (x j) (x (j+1))))
    (same : ∀ j<N, EqOn U (piece j) (Ioo (x j) (x (j+1)))) :
    ∃ V : ℝ→ℝ, FiniteProfile V ∧
      (∀ j<N, EqOn V (piece j) (Ico (x j) (x (j+1)))) ∧
      (∀ j, N=j+1 → V (x N)=piece j (x N)) ∧
      U =ᵐ[volume.restrict (Icc (x 0) (x N))] V := by
  obtain ⟨V,hV,hp,he⟩ := finiteProfile_of_closed_cells N x piece step cont
  refine ⟨V,hV,hp,he,?_⟩
  have interior (j : ℕ) (h : j≤N) (t : ℝ) (ht : t∈Icc (x 0) (x j)) (hn : t∉range x) :
      ∃ i<j, t∈Ioo (x i) (x (i+1)) := by
    induction j with
    | zero => exact (hn ⟨0,le_antisymm ht.1 ht.2⟩).elim
    | succ k ih =>
      by_cases ht' : t≤x k
      · obtain ⟨i,hi,hi'⟩ := ih (by omega) ⟨ht.1,ht'⟩
        exact ⟨i,by omega,hi'⟩
      · exact ⟨k,by omega,lt_of_not_ge ht',lt_of_le_of_ne ht.2 (fun hte => hn ⟨k+1,hte.symm⟩)⟩
  have hnull : ∀ᵐ t : ℝ ∂volume, t∉range x := by
    rw [ae_iff]
    simpa [Set.range] using! (countable_range x).measure_zero volume
  filter_upwards [ae_restrict_of_ae hnull,ae_restrict_mem (μ:=volume) measurableSet_Icc] with t hn ht
  obtain ⟨j,hj,hjt⟩ := interior N le_rfl t ht hn
  exact (same j hj hjt).trans (hp j hj ⟨hjt.1.le,hjt.2⟩).symm

end ABCFormal.ProfileTransfer
