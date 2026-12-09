import ABCFormal.PoschlTrial

/-! Uniform compact mass for normalized nonnegative Dirichlet preparations
with bounded kinetic and potential energy. The constants are simultaneous
in the state and the barrier height. -/
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace ABCFormal.PoschlTeller

/-- Data needed for concentration; no eigenfunction equation is used here. -/
structure PreparedEnergy (ψ dψ V : ℝ → ℝ) (E : ℝ) : Prop where
  cont : Continuous ψ
  dcont : Continuous dψ
  deriv : ∀ x, 0≤x → HasDerivAt ψ (dψ x) x
  wall : ψ 0=0
  nonneg : ∀ x, 0≤x → 0≤ψ x
  mass_int : IntegrableOn (fun x => ψ x^2) (Ioi 0)
  normalized : (∫ x in Ioi (0:ℝ), ψ x^2)=1
  kin_int : IntegrableOn (fun x => dψ x^2) (Ioi 0)
  kinetic : (∫ x in Ioi (0:ℝ), dψ x^2)≤E
  pot_int : IntegrableOn (fun x => V x*ψ x^2) (Ioi 0)
  pot_nonneg : ∀ x, 0≤x → 0≤V x
  potential : (∫ x in Ioi (0:ℝ), V x*ψ x^2)≤E

theorem PreparedEnergy.point_bound {ψ dψ V : ℝ → ℝ} {E x : ℝ}
    (h : PreparedEnergy ψ dψ V E) (hx : 0≤x) : ψ x^2 ≤ 1+E := by
  have hder (y : ℝ) (hy : y∈uIcc 0 x) : HasDerivAt (fun z => ψ z^2) (2*ψ y*dψ y) y := by
    simpa using (h.deriv y (uIcc_of_le hx ▸ hy).1).fun_pow 2
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (((continuous_const.mul h.cont).mul h.dcont).intervalIntegrable _ _)
  rw [h.wall] at hf
  have hc := intervalIntegral.integral_mono_on (μ:=volume) hx
    (((continuous_const.mul h.cont).mul h.dcont).intervalIntegrable _ _)
    (((h.cont.pow 2).add (h.dcont.pow 2)).intervalIntegrable 0 x)
    (fun y _ => show 2*ψ y*dψ y≤ψ y^2+dψ y^2 by nlinarith [sq_nonneg (ψ y-dψ y)])
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at hc
  rw [hf,intervalIntegral.integral_of_le hx] at hc
  have hh := setIntegral_mono_set (h.mass_int.add h.kin_int)
    (Eventually.of_forall (fun y => add_nonneg (sq_nonneg (ψ y)) (sq_nonneg (dψ y))))
    (Eventually.of_forall (fun y (hy:y∈Ioc 0 x) => show y∈Ioi (0:ℝ) from hy.1))
  change (∫ y in Ioc 0 x, ψ y^2+dψ y^2) ≤ ∫ y in Ioi (0:ℝ), ψ y^2+dψ y^2 at hh
  rw [integral_add h.mass_int h.kin_int,h.normalized] at hh
  simpa only [zero_pow (by decide : 2≠0),sub_zero] using hc.trans (hh.trans (by linarith [h.kinetic]))

/-- If the potential beyond R costs at least four times the energy cap, an
explicit amount of the positive source survives on the fixed interval. -/
theorem PreparedEnergy.compact_overlap {ψ dψ V : ℝ → ℝ} {E R : ℝ}
    (h : PreparedEnergy ψ dψ V E) (hE : 0≤E) (hR : 1≤R)
    (hfloor : ∀ x, R≤x → 4*(1+E)≤V x) :
    1/(8*(1+E)^2) ≤ (∫ x in (0:ℝ)..R, x*ψ x) ∧
      (∫ x in (0:ℝ)..R, ψ x) ≤ R*(1+E) := by
  let K := 1+E
  have hK : 0<K := by dsimp [K]; linarith
  have hK1 : 1≤K := by dsimp [K]; linarith
  let δ := 1/(4*K)
  have hd : 0<δ := by dsimp [δ]; positivity
  have hdR : δ≤R := by
    apply le_trans _ hR
    rw [show δ=1/(4*K) from rfl,div_le_iff₀ (by positivity)]
    linarith
  have hR0 : 0≤R := by linarith
  let sqψ := fun x => ψ x^2
  let H := fun x => x*ψ x
  have hH : Continuous H := continuous_id.mul h.cont
  have hs : Continuous sqψ := h.cont.pow 2
  have hlin (x : ℝ) (hx : 0≤x) : ψ x≤K := by
    by_contra! ha
    have hg := h.point_bound hx
    change ψ x^2 ≤ K at hg
    nlinarith [mul_pos (sub_pos.mpr ha) (by linarith : 0<ψ x+K),mul_nonneg hK.le (sub_nonneg.mpr hK1)]
  have hlow : (∫ x in (0:ℝ)..δ, sqψ x) ≤ 1/4 := by
    have hi := intervalIntegral.integral_mono_on (μ:=volume) hd.le (hs.intervalIntegrable 0 δ)
      (continuous_const.intervalIntegrable 0 δ) (fun x hx => h.point_bound hx.1)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
    apply hi.trans_eq
    change (1/(4*K))*K=1/4
    field_simp
  have htail : (∫ x in Ioi R, sqψ x) ≤ 1/4 := by
    have hi := h.mass_int.mono_set (Ioi_subset_Ioi hR0)
    have hv := h.pot_int.mono_set (Ioi_subset_Ioi hR0)
    have hcmp : (∫ x in Ioi R, 4*K*sqψ x) ≤ ∫ x in Ioi R, V x*ψ x^2 := by
      apply integral_mono_ae (hi.const_mul _) hv
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      exact mul_le_mul_of_nonneg_right (hfloor x hx.le) (sq_nonneg _)
    have hv' := setIntegral_mono_set h.pot_int (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      exact mul_nonneg (h.pot_nonneg x hx.le) (sq_nonneg _))
      (Eventually.of_forall (fun x (hx : x∈Ioi R) => (show x ∈ Ioi (0:ℝ) from hR0.trans_lt hx)))
    rw [integral_const_mul] at hcmp
    have he := hcmp.trans (hv'.trans h.potential)
    apply le_of_not_gt
    intro hn
    have hi' := mul_lt_mul_of_pos_left hn (by positivity : 0<4*K)
    dsimp [K] at hi'; dsimp [K] at he
    linarith
  have htot : (∫ x in (0:ℝ)..R, sqψ x)+(∫ x in Ioi R, sqψ x)=1 := by
    rw [intervalIntegral.integral_of_le hR0,← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h.mass_int.mono_set Ioc_subset_Ioi_self) (h.mass_int.mono_set (Ioi_subset_Ioi hR0)),
      Ioc_union_Ioi_eq_Ioi hR0]
    exact h.normalized
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hs.intervalIntegrable 0 δ)
    (hs.intervalIntegrable δ R)
  have hm : (1/2:ℝ) ≤ ∫ x in δ..R, sqψ x := by linarith
  have hmid : δ*(∫ x in δ..R, sqψ x) ≤ K*∫ x in δ..R, H x := by
    simp only [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (μ:=volume) hdR ((continuous_const.mul hs).intervalIntegrable _ _)
      ((continuous_const.mul hH).intervalIntegrable _ _)
    intro x hx
    have hψ := h.nonneg x (hd.le.trans hx.1)
    calc δ*sqψ x = (δ*ψ x)*ψ x := by dsimp [sqψ]; ring
         _ ≤ (x*K)*ψ x := mul_le_mul_of_nonneg_right (mul_le_mul hx.1 (hlin x (hd.le.trans hx.1)) hψ (hd.le.trans hx.1)) hψ
         _ = K*H x := by dsimp [H]; ring
  have hsub : (∫ x in δ..R, H x) ≤ ∫ x in (0:ℝ)..R, H x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hH.intervalIntegrable 0 δ)
      (hH.intervalIntegrable δ R)]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hd.le
      (fun x hx => mul_nonneg hx.1 (h.nonneg x hx.1)))
  constructor
  · have hsmall := (mul_le_mul_of_nonneg_left hm hd.le).trans
      (hmid.trans (mul_le_mul_of_nonneg_left hsub hK.le))
    have hbound : (1/(8*K^2)) * K = δ*(1/2) := by dsimp [δ]; field_simp; ring
    exact (le_of_mul_le_mul_right (hbound.trans_le (by simpa only [mul_comm K] using hsmall)) hK)
  · have hhi := intervalIntegral.integral_mono_on (μ:=volume) hR0 (h.cont.intervalIntegrable 0 R)
      (continuous_const.intervalIntegrable 0 R) (fun x hx => hlin x hx.1)
    simpa [intervalIntegral.integral_const] using hhi

/-- Uniform potential barrier to the right of an inner point R before the crest. -/
theorem capped_tail_floor {c q R x : ℝ} (hc : 0<c) (hq : 0<q) (hB : R≤log (c*q))
    (hx : R≤x) : (exp R/c)^2 ≤ cappedPotential q (log (c*q)) x := by
  let B := log (c*q)
  let y := min x B
  have h1 : R ≤ y := le_min hx hB
  have h2 : y≤B := min_le_right _ _
  have h3 : exp (y-B) ≤ exp (B-y) := Real.exp_le_exp.mpr (by linarith)
  have hcos : cosh (y-B) ≤ exp (B-R) := by
    rw [cosh_eq,neg_sub]
    apply le_trans _ (Real.exp_le_exp.mpr (sub_le_sub_left h1 B))
    linarith
  rw [Real.exp_sub,show exp B=c*q from exp_log (mul_pos hc hq)] at hcos
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_div_iff₀ hc (cosh_pos (y-B))).mpr
  have h := (le_div_iff₀ (exp_pos R)).mp hcos
  linarith

/-- A common, explicit observation interval for an entire capped family. -/
def preparationRadius (c E : ℝ) : ℝ := max 1 (log (2*c*(1+E)))

theorem capped_compact_overlap {ψ dψ : ℝ → ℝ} {c E q : ℝ}
    (hc : 0<c) (hE : 0≤E) (hq : 0<q) (hB : preparationRadius c E ≤ log (c*q))
    (h : PreparedEnergy ψ dψ (cappedPotential q (log (c*q))) E) :
    1/(8*(1+E)^2) ≤ (∫ x in (0:ℝ)..preparationRadius c E, x*ψ x) ∧
      (∫ x in (0:ℝ)..preparationRadius c E, ψ x) ≤ preparationRadius c E*(1+E) := by
  apply h.compact_overlap hE (le_max_left ..)
  intro x hx
  apply le_trans _ (capped_tail_floor hc hq hB hx)
  have hh : 2*c*(1+E) ≤ exp (preparationRadius c E) := by
    simpa only [preparationRadius, Real.exp_log (show 0<2*c*(1+E) by positivity)] using
      Real.exp_le_exp.mpr (le_max_right 1 (log (2*c*(1+E))))
  have h2 : 2*(1+E) ≤ exp (preparationRadius c E)/c :=
    (le_div_iff₀ hc).mpr (by linarith)
  exact le_trans (by nlinarith [sq_nonneg E] : 4*(1+E) ≤ (2*(1+E))^2)
    (pow_le_pow_left₀ (by positivity) h2 2)

end ABCFormal.PoschlTeller
