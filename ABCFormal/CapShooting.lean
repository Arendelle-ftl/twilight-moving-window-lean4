import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! First positive solution of a finite-interval shooting problem, matched
to the logarithmic derivative of an exponentially decaying cap. -/
noncomputable section
namespace ABCFormal.CapShooting
open Set Filter
open scoped Topology

/-- Interior positivity, the strict nodeless Robin ground-state condition,
and existence strictly below a trial energy. The first Dirichlet energy is
found by minimizing over the compact set of energies with a spatial zero. -/
theorem exists_robin_positive {S dS : ℝ→ℝ→ℝ} {m B Ehi δ : ℝ}
    (hB : 0<B) (hE : 0<Ehi) (hm : Ehi<m) (hδ : 0<δ)
    (hc : Continuous (fun p : ℝ×ℝ => S p.1 p.2))
    (hcd : Continuous (fun E => dS E B))
    (hd : ∀ E∈Icc 0 Ehi, ∀ x∈Ioc 0 B, HasDerivAt (S E) (dS E x) x)
    (hsimple : ∀ E∈Icc 0 Ehi, ∀ x∈Ioc 0 B, S E x=0 → dS E x≠0)
    (hnear : ∀ E∈Icc 0 Ehi, ∀ x∈Ioc 0 δ, 0<S E x)
    (hzero : ∀ x∈Ioc 0 B, 0<S 0 x) (hzeroD : 0≤dS 0 B)
    (hhi : ∃ x∈Ioc 0 B, S Ehi x≤0) :
    ∃ E∈Ioo 0 Ehi, (∀ x∈Ioc 0 B, 0<S E x) ∧ dS E B+Real.sqrt (m-E)*S E B=0 := by
  classical
  let T : Set (ℝ×ℝ) := (Icc 0 Ehi ×ˢ Icc δ B) ∩ {p | S p.1 p.2≤0}
  have hT : IsCompact T := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hc continuous_const)
  obtain ⟨x,hx,hneg⟩ := hhi
  have hδx : δ≤x := by
    by_contra! hn
    exact (not_le_of_gt (hnear Ehi ⟨hE.le,le_rfl⟩ x ⟨hx.1,hn.le⟩)) hneg
  have hnT : T.Nonempty := ⟨(Ehi,x),⟨⟨⟨hE.le,le_rfl⟩,⟨hδx,hx.2⟩⟩,hneg⟩⟩
  obtain ⟨P,hP,hmin⟩ := hT.exists_isMinOn hnT (continuous_fst : Continuous (Prod.fst : ℝ×ℝ→ℝ)).continuousOn
  let D := P.1
  have hDr : D∈Icc 0 Ehi := hP.1.1
  have hPr : P.2∈Icc δ B := hP.1.2
  have hPx : P.2∈Ioc 0 B := ⟨hδ.trans_le hPr.1,hPr.2⟩
  have hD0 : 0<D := by
    rcases hDr.1.eq_or_lt with h|h
    · have hp : S D P.2≤0 := hP.2
      rw [← h] at hp
      exact ((not_le_of_gt (hzero _ hPx)) hp).elim
    · exact h
  have hbelow {e : ℝ} (he : 0≤e) (hed : e<D) {y : ℝ} (hy : y∈Ioc 0 B) : 0<S e y := by
    by_cases hδy : y≤δ
    · exact hnear e ⟨he,hed.le.trans hDr.2⟩ y ⟨hy.1,hδy⟩
    · by_contra! hz
      have ht : (e,y)∈T := ⟨⟨⟨he,hed.le.trans hDr.2⟩,⟨(not_le.mp hδy).le,hy.2⟩⟩,hz⟩
      exact (not_le_of_gt hed) ((isMinOn_iff.mp hmin) (e,y) ht)
  have hnon {y : ℝ} (hy : y∈Ioc 0 B) : 0≤S D y := by
    by_contra! h
    have hc' : Continuous (fun E : ℝ => S E y) := hc.comp (continuous_id.prodMk continuous_const)
    obtain ⟨e,he,hf⟩ := intermediate_value_Ioo' hD0.le hc'.continuousOn (show 0∈Ioo (S D y) (S 0 y) from ⟨h,hzero _ hy⟩)
    exact (hbelow he.1.le he.2 hy).ne' hf
  have hP0 : S D P.2=0 := le_antisymm hP.2 (hnon hPx)
  have heq : P.2=B := by
    by_contra hn
    have hlt : P.2<B := lt_of_le_of_ne hPr.2 hn
    have hminX : IsLocalMin (S D) P.2 := by
      filter_upwards [Ioo_mem_nhds hPx.1 hlt] with y hy
      rw [hP0]
      exact hnon ⟨hy.1,hy.2.le⟩
    exact hsimple D hDr _ hPx hP0 ((hd D hDr _ hPx).deriv ▸ hminX.deriv_eq_zero)
  have hDB : S D B=0 := heq ▸ hP0
  have hdx := hd D hDr B ⟨hB,le_rfl⟩
  have hder : dS D B≤0 := by
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hdx).mono_left (nhdsLT_le_nhdsNE B)
    apply le_of_tendsto hlim
    filter_upwards [(mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hB) : Ioi 0 ∈ 𝓝[<] B),self_mem_nhdsWithin] with y hy0 hyB
    have hy' : y<B := hyB
    rw [slope_def_field,hDB,sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hnon ⟨hy0,hy'.le⟩) (sub_nonpos.mpr hy'.le)
  have hder' : dS D B<0 := lt_of_le_of_ne hder (hsimple D hDr B ⟨hB,le_rfl⟩ hDB)
  let H := fun e : ℝ => dS e B+Real.sqrt (m-e)*S e B
  have hH : Continuous H :=
    hcd.add ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul
      (hc.comp (continuous_id.prodMk continuous_const)))
  have hH0 : 0<H 0 := by
    dsimp [H]; rw [sub_zero]
    exact add_pos_of_nonneg_of_pos hzeroD (mul_pos (Real.sqrt_pos.mpr (hE.trans hm)) (hzero _ ⟨hB,le_rfl⟩))
  have hHD : H D<0 := by simpa [H,hDB] using hder'
  obtain ⟨e,he,hR⟩ := intermediate_value_Ioo' hD0.le hH.continuousOn
      (show 0∈Ioo (H D) (H 0) from ⟨hHD,hH0⟩)
  exact ⟨e,⟨he.1,he.2.trans_le hDr.2⟩,fun y hy => hbelow he.1.le he.2 hy,hR⟩

end ABCFormal.CapShooting
