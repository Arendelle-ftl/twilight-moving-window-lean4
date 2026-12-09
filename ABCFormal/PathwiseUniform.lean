import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! A path criterion for varying momentum. Every exceptional sequence of
heights has a strictly increasing subsequence on which the moving momenta
extend to a single path defined at every real height. -/

noncomputable section
namespace ABCFormal
open Filter Set
open scoped Topology

theorem pathwise_joint_limit {F : ℝ → ℂ → ℂ} {p z : ℂ}
    (hpath : ∀ P : ℝ → ℂ, Tendsto P atTop (𝓝 p) → Tendsto (fun q => F q (P q)) atTop (𝓝 z)) :
    Tendsto (fun t : ℝ × ℂ => F t.1 t.2) (atTop ×ˢ 𝓝 p) (𝓝 z) := by
  classical
  by_contra hn
  obtain ⟨S,hS,hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨s,hs,hsbad⟩ := exists_seq_forall_of_frequently hbad
  have ht : Tendsto (fun n => (s n).1) atTop atTop := tendsto_fst.comp hs
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop ht
  let q : ℕ → ℝ := fun n => (s (φ n)).1
  let y : ℕ → ℂ := fun n => (s (φ n)).2
  have hq : StrictMono q := hm
  have hqt : Tendsto q atTop atTop := ht.comp hφ.tendsto_atTop
  have hy : Tendsto y atTop (𝓝 p) := (tendsto_snd.comp hs).comp hφ.tendsto_atTop
  let P := Function.extend q y (fun _ => p)
  have hP : Tendsto P atTop (𝓝 p) := by
    intro T hT
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hy.eventually hT)
    change ∀ᶠ a in atTop, P a ∈ T
    filter_upwards [eventually_ge_atTop (q N)] with a ha
    by_cases hw : ∃ n, q n=a
    · obtain ⟨n,rfl⟩ := hw
      change Function.extend q y (fun _ => p) (q n) ∈ T
      rw [hq.injective.extend_apply]
      exact hN n (hq.le_iff_le.mp ha)
    · change Function.extend q y (fun _ => p) a ∈ T
      rw [Function.extend_apply' _ _ _ hw]
      exact mem_of_mem_nhds hT
  obtain ⟨n,hn⟩ := (((hpath P hP).comp hqt).eventually hS).exists
  change F (q n) (Function.extend q y (fun _ => p) (q n)) ∈ S at hn
  rw [hq.injective.extend_apply] at hn
  exact hsbad (φ n) hn

theorem pathwise_locallyUniform {U : Set ℂ} (hU : IsOpen U) {F : ℝ → ℂ → ℂ} {w : ℂ → ℂ}
    (hw : ContinuousOn w U)
    (hpath : ∀ p ∈ U, ∀ P : ℝ → ℂ, Tendsto P atTop (𝓝 p) → Tendsto (fun q => F q (P q)) atTop (𝓝 (w p))) :
    TendstoLocallyUniformlyOn F w atTop U := by
  apply hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro p hp
  have hF := pathwise_joint_limit (hpath p hp)
  have hW : Tendsto (fun t : ℝ × ℂ => w t.2) (atTop ×ˢ 𝓝 p) (𝓝 (w p)) :=
    (hw.continuousAt (hU.mem_nhds hp)).tendsto.comp tendsto_snd
  exact (hW.prodMk_nhds hF).mono_right (nhds_le_uniformity _)

/-- Height-path convergence forces continuity of the limiting function,
even if no continuity of the finite-height family was assumed. -/
theorem pathwise_continuousOn {U : Set ℂ} {F : ℝ → ℂ → ℂ} {w : ℂ → ℂ}
    (hpath : ∀ p ∈ U, ∀ P : ℝ → ℂ, Tendsto P atTop (𝓝 p) → Tendsto (fun q => F q (P q)) atTop (𝓝 (w p))) :
    ContinuousOn w U := by
  intro p hp
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have h := Metric.tendsto_nhds.mp (pathwise_joint_limit (hpath p hp)) (ε/2) (half_pos hε)
  obtain ⟨S,hS,T,hT,hST⟩ := mem_prod_iff.mp h
  obtain ⟨δ,hδ,hδT⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨δ,hδ,?_⟩
  intro y hy hdist
  have hyT := hδT (show y ∈ Metric.ball p δ from hdist)
  have hf := hpath y hy (fun _ => y) tendsto_const_nhds
  have hh : dist (w y) (w p) ≤ ε/2 := le_of_tendsto
    (hf.dist (tendsto_const_nhds (x:=w p))) (Filter.mem_of_superset hS (fun q hq =>
      (show dist (F q y) (w p) < ε/2 from hST (a:=(q,y)) ⟨hq,hyT⟩).le))
  exact hh.trans_lt (half_lt_self hε)

theorem pathwise_locallyUniform' {U : Set ℂ} (hU : IsOpen U) {F : ℝ → ℂ → ℂ} {w : ℂ → ℂ}
    (hpath : ∀ p ∈ U, ∀ P : ℝ → ℂ, Tendsto P atTop (𝓝 p) → Tendsto (fun q => F q (P q)) atTop (𝓝 (w p))) :
    TendstoLocallyUniformlyOn F w atTop U :=
  pathwise_locallyUniform hU (pathwise_continuousOn hpath) hpath

end ABCFormal
