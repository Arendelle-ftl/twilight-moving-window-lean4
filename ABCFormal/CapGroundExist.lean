import ABCFormal.CapShooting
import ABCFormal.RealShooting
import ABCFormal.PoschlTrial
import ABCFormal.Volterra

/-! Construct the positive Robin mode for the actual translated Pöschl–Teller
cavity. Its eigenenergy stays bounded as the crest height tends to infinity. -/
noncomputable section
namespace ABCFormal.CapShooting
open Set Filter ABCFormal.Compact
open scoped Topology

/-- The shooting solutions are positive near the wall, uniformly for energies in a compact
interval: the slope is jointly continuous and equals one at the wall. -/
theorem uniform_wall_positive {V : ℝ→ℝ} (hV : Continuous V) (Ehi : ℝ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ E∈Icc 0 Ehi, ∀ x∈Ioc 0 δ, 0<(canonicalTransfer hV).shoot E x := by
  let T := canonicalTransfer hV
  let K := (Icc 0 Ehi) ×ˢ ({0}:Set ℝ)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hc := Transfer.canonical_slope_joint hV
  have hopen : IsOpen {t : ℝ×ℝ | 0<T.slope t.1 t.2} := isOpen_lt continuous_const hc
  have hsub : K ⊆ {t : ℝ×ℝ | 0<T.slope t.1 t.2} := by
    intro t ht
    change 0<T.slope t.1 t.2
    rw [show t.2=0 from ht.2,(T.shoot_initial t.1).2]; norm_num
  obtain ⟨δ,hδ,hd⟩ := hK.exists_cthickening_subset_open hopen hsub
  refine ⟨δ,hδ,?_⟩
  intro E hE x hx
  have hv (y : ℝ) (hy : y∈Icc 0 δ) : 0<T.slope E y := by
    apply @hd (E,y)
    apply Metric.mem_cthickening_of_dist_le (E,y) (E,0) δ K ⟨hE,rfl⟩
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg hy.1] using (show 0≤δ ∧ y≤δ from ⟨hδ.le,hy.2⟩)
  have hmon : StrictMonoOn (T.shoot E) (Icc 0 δ) := strictMonoOn_of_deriv_pos (convex_Icc ..)
    ((continuous_iff_continuousAt.mpr (fun y => (T.shoot_ode E y).1.continuousAt)).continuousOn)
    (fun y hy => by rw [(T.shoot_ode E y).1.deriv]; exact hv y (interior_subset hy))
  have H := hmon (left_mem_Icc.mpr hδ.le) ⟨hx.1.le,hx.2⟩ hx.1
  simpa only [(T.shoot_initial E).1] using H

theorem canonical_robin_ground {V : ℝ→ℝ} (hV : Continuous V) (hn : ∀ x, 0≤x → 0≤V x)
    {B m Ehi : ℝ} (hB : 1≤B) (hE : 0<Ehi) (hm : Ehi<m)
    (htrial : ∀ x∈Icc 0 1, V x+Real.pi^2≤Ehi) :
    ∃ E∈Ioo 0 Ehi, (∀ x∈Ioc 0 B, 0<(canonicalTransfer hV).shoot E x) ∧
      (canonicalTransfer hV).slope E B+
        Real.sqrt (m-E)*(canonicalTransfer hV).shoot E B=0 := by
  let T := canonicalTransfer hV
  have hzero : DirichletZeroSolution V (T.shoot 0) (T.slope 0) := by
    refine ⟨(continuous_iff_continuousAt.mpr (fun x => (T.shoot_ode 0 x).1.continuousAt)).continuousOn,
      (continuous_iff_continuousAt.mpr (fun x => (T.shoot_ode 0 x).2.continuousAt)).continuousOn,
      (T.shoot_initial 0).1,(T.shoot_initial 0).2,fun x _ => (T.shoot_ode 0 x).1.hasDerivWithinAt,?_⟩
    intro x _
    simpa only [sub_zero] using (T.shoot_ode 0 x).2.hasDerivWithinAt (s:=Ici x)
  have hzero' := hzero.lower_bounds hn
  obtain ⟨δ,hδ,hnr⟩ := uniform_wall_positive hV Ehi
  obtain ⟨x,hx,hneg⟩ := T.sine_crossing htrial
  apply exists_robin_positive (δ:=δ) (zero_lt_one.trans_le hB) hE hm hδ T.shoot_joint
    ((Transfer.canonical_slope_joint hV).comp (continuous_id.prodMk continuous_const))
    (fun E _ x _ => (T.shoot_ode E x).1)
    (fun E _ x _ => T.shoot_nondegenerate E x) hnr
    (fun x hx => hx.1.trans_le (hzero' x hx.1.le).1)
    (zero_le_one.trans (hzero' B (zero_le_one.trans hB)).2)
  exact ⟨x,⟨hx.1,hx.2.trans hB⟩,hneg⟩

def energyUpper (c : ℝ) : ℝ := (2*Real.exp 1/c)^2+Real.pi^2

theorem cavity_robin_ground {c : ℝ} (hc : 0<c) :
    ∀ᶠ q : ℝ in atTop,
      let B := Real.log (c*q)
      let V := ABCFormal.PoschlTeller.cappedPotential q B
      ∃ E∈Ioo 0 (energyUpper c), ∃ u du : ℝ→ℝ,
        u 0=0 ∧ du 0=1 ∧ (∀ x, HasDerivAt u (du x) x ∧ HasDerivAt du ((V x-E)*u x) x) ∧
        (∀ x∈Ioc 0 B, 0<u x) ∧ du B+Real.sqrt (q^2-E)*u B=0 := by
  have hb := (Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop hc tendsto_id)).eventually_ge_atTop 1
  have hq2 := (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0) :
    Tendsto (fun q:ℝ => q^2) atTop atTop).eventually_gt_atTop (energyUpper c)
  filter_upwards [hb,hq2,eventually_gt_atTop (0:ℝ)] with q hB hC hq
  let B := Real.log (c*q)
  let V := ABCFormal.PoschlTeller.cappedPotential q B
  have hV : Continuous V := ABCFormal.PoschlTeller.cappedPotential_continuous q B
  have hT (x : ℝ) (hx : x∈Icc 0 1) : V x+Real.pi^2 ≤ energyUpper c := by
    apply add_le_add_left
    change ABCFormal.PoschlTeller.potential q B (min x B) ≤ _
    rw [min_eq_left (show x ≤ B from hx.2.trans hB)]
    exact (ABCFormal.PoschlTeller.potential_cavity_inner_bound hc hq x).trans
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2) (by norm_num)) hc.le) 2)
  obtain ⟨E,hE,hpos,hR⟩ := canonical_robin_ground hV (fun x _ => sq_nonneg _) hB
    (by dsimp [energyUpper]; positivity : 0<energyUpper c) hC hT
  let T := canonicalTransfer hV
  exact ⟨E,hE,T.shoot E,T.slope E,(T.shoot_initial E).1,(T.shoot_initial E).2,T.shoot_ode E,hpos,hR⟩

end ABCFormal.CapShooting
