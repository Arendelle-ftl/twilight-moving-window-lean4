import ABCFormal.ProfileCapRatio
import ABCFormal.ProfileTransfer
import ABCFormal.PathwiseUniform

/-! The cap boundary numerator is a convex combination of the two
normalized transfer outputs. Neither comparison scale must dominate.
We apply the pairing identity to the actual piecewise Cauchy column. -/
noncomputable section
namespace ABCFormal.ProfileCap
open Filter Complex Set ABCFormal.ProfileTransfer
open scoped Topology Interval

theorem weighted_limit {K A h : ℝ → ℝ} {v y : ℝ → ℂ} {c : ℂ}
    (hK : ∀ᶠ q in atTop, 0<K q) (hA : ∀ᶠ q in atTop, 0<A q) (hh : ∀ᶠ q in atTop, 0≤h q)
    (hv : Tendsto (fun q => v q/(K q:ℂ)) atTop (𝓝 c))
    (hy : Tendsto (fun q => y q/(A q:ℂ)) atTop (𝓝 c)) :
    Tendsto (fun q => (v q+(h q:ℂ)*y q)/((K q+h q*A q:ℝ):ℂ)) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp hy (ε/2) (half_pos hε),hK,hA,hh] with q hvq hyq hk ha hh
  let d := K q+h q*A q
  have hd : 0<d := add_pos_of_pos_of_nonneg hk (mul_nonneg hh ha.le)
  have heq : (v q+(h q:ℂ)*y q)/(d:ℂ)-c =
      ((K q/d:ℝ):ℂ)*(v q/(K q:ℂ)-c)+((h q*A q/d:ℝ):ℂ)*(y q/(A q:ℂ)-c) := by
    push_cast
    field_simp [hd.ne',hk.ne',ha.ne']
    dsimp [d]; push_cast; ring
  rw [dist_eq_norm]
  change ‖(v q+(h q:ℂ)*y q)/(d:ℂ)-c‖ < ε
  rw [heq]
  calc
    _ ≤ _ := norm_add_le _ _
    _ = K q/d*‖v q/(K q:ℂ)-c‖ + (h q*A q/d)*‖y q/(A q:ℂ)-c‖ := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hk.le hd.le),
        abs_of_nonneg (div_nonneg (mul_nonneg hh ha.le) hd.le)]
    _ ≤ ‖v q/(K q:ℂ)-c‖ + ‖y q/(A q:ℂ)-c‖ := by
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hd).mpr
        (le_add_of_nonneg_right (mul_nonneg hh ha.le)))) (mul_le_of_le_one_left (norm_nonneg _)
          ((div_le_one hd).mpr (le_add_of_nonneg_left hk.le)))
    _ < ε := by rw [←dist_eq_norm,←dist_eq_norm]; linarith

/-- The boundary condition for the decaying cap is v+h y. Both output
coordinates of the well regular column have the same normalized limit. -/
theorem robin_numerator {U : Set ℂ} (hU : IsOpen U) {y v : ℝ → ℂ → ℂ}
    {K A h : ℝ → ℝ} {f : ℂ → ℂ}
    (hK : ∀ᶠ q in atTop, 0<K q) (hA : ∀ᶠ q in atTop, 0<A q) (hh : ∀ᶠ q in atTop, 0≤h q)
    (hv : ∀ z ∈ U, ∀ Z : ℝ→ℂ, Tendsto Z atTop (𝓝 z) →
      Tendsto (fun q => v q (Z q)/(K q:ℂ)) atTop (𝓝 (f z)))
    (hy : ∀ z ∈ U, ∀ Z : ℝ→ℂ, Tendsto Z atTop (𝓝 z) →
      Tendsto (fun q => y q (Z q)/(A q:ℂ)) atTop (𝓝 (f z))) :
    TendstoLocallyUniformlyOn
      (fun q z => (v q z+(h q:ℂ)*y q z)/((K q+h q*A q:ℝ):ℂ)) f atTop U :=
  ABCFormal.pathwise_locallyUniform' hU
    (fun z hz Z hZ => weighted_limit hK hA hh (hv z hz Z hZ) (hy z hz Z hZ))

def sourceOverlap {V : ℝ → ℝ} (T : Column V) (b : ℝ) (z e : ℂ) (h : ℝ) : ℂ :=
  overlap b z h (T.y z) (T.v z) (T.y e)

/-- Full-cap transform ratio at the actual energies, directly from the
regular column and its Robin condition. This conclusion is invariant under
normalizing the capped wave. -/
theorem column_overlap_ratio {V : ℝ → ℝ → ℝ} (T : ∀ q, Column (V q))
    {U : Set ℂ} {b : ℝ} {E : ℂ} {p : ℝ→ℂ} {e h K A : ℝ → ℝ} {f : ℂ→ℂ}
    (hb : 0≤b) (hU : IsOpen U) (hU0 : (0:ℂ)∈U) (hUE : E∈U) (hE : E≠0)
    (hder : deriv f E≠0) (hK : ∀ᶠ q in atTop, 0<K q) (hA : ∀ᶠ q in atTop, 0<A q)
    (hh : Tendsto h atTop atTop) (hp : Tendsto p atTop (𝓝 E))
    (he : Tendsto (fun q => (e q : ℂ)) atTop (𝓝 E))
    (hne : ∀ᶠ q in atTop, p q≠(e q:ℂ)) (hepos : ∀ᶠ q in atTop, 0≤e q)
    (hwall : ∀ q z, (T q).y z 0=0)
    (hRobin : ∀ᶠ q in atTop, (T q).v (e q) b+(h q:ℂ)*(T q).y (e q) b=0)
    (hexit : ∀ᶠ q in atTop, (T q).y (e q) b≠0)
    (hv : ∀ z∈U, ∀ Z : ℝ→ℂ, Tendsto Z atTop (𝓝 z) →
      Tendsto (fun q => (T q).v (Z q) b/(K q:ℂ)) atTop (𝓝 (f z)))
    (hy : ∀ z∈U, ∀ Z : ℝ→ℂ, Tendsto Z atTop (𝓝 z) →
      Tendsto (fun q => (T q).y (Z q) b/(A q:ℂ)) atTop (𝓝 (f z))) :
    Tendsto (fun q => sourceOverlap (T q) b 0 (e q) (h q) /
      sourceOverlap (T q) b (p q) (e q) (h q)) atTop (𝓝 ((f 0/(0-E))/deriv f E)) := by
  let F := fun q z => ((T q).v z b+(h q:ℂ)*(T q).y z b)/((K q+h q*A q:ℝ):ℂ)
  let w := fun q => ((h q:ℂ)^2+(e q:ℂ))*(T q).y (e q) b*((K q+h q*A q:ℝ):ℂ)
  let J := fun q z => sourceOverlap (T q) b z (e q) (h q)
  have hQ : Tendsto (fun q => (((h q:ℂ)^2)⁻¹)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ)≠0)).comp hh)
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h
  have hhp := hh.eventually_gt_atTop 0
  have h0 : ∀ᶠ q in atTop, (h q:ℂ)^2+p q≠0 := by
    have hlim := (hp.mul hQ).add_const 1
    simp only [mul_zero,zero_add] at hlim
    filter_upwards [hlim.eventually_ne one_ne_zero,hhp] with q hq hhh
    intro hc
    apply hq
    have hn : (h q:ℂ)≠0 := ofReal_ne_zero.mpr hhh.ne'
    field_simp [hn]
    linear_combination hc
  apply threshold_to_pole_overlap (F:=F) (J:=J) (e:=fun q => (e q:ℂ))
    (Q:=fun q => (h q:ℂ)^2) (w:=w) hU hU0 hUE hE hder
    (robin_numerator hU hK hA (hh.eventually_ge_atTop 0) hv hy)
    (Eventually.of_forall (fun q z _ => ((((T q).av b z).add
      (analyticAt_const.mul ((T q).ay b z))).differentiableAt.div_const _).differentiableWithinAt))
    hp he hne ?_ hQ ?_ ?_ ?_
  · filter_upwards [hRobin] with q hq; simp [F,hq]
  · filter_upwards [hhp] with q hq; exact pow_ne_zero _ (ofReal_ne_zero.mpr hq.ne')
  · filter_upwards [hhp,hepos,hK,hA,hexit] with q hq he hk ha hx
    have h1 : 0<h q^2+e q := add_pos_of_pos_of_nonneg (sq_pos_of_pos hq) he
    have h2 : 0<K q+h q*A q := by positivity
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast h1.ne') hx) (ofReal_ne_zero.mpr h2.ne')
  · filter_upwards [hRobin,hhp,h0,hK,hA] with q hr hh hqp hk ha
    intro z hz
    have hne' : (h q:ℂ)^2+z≠0 := by
      rcases hz with rfl|hz
      · simpa using pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh.ne')
      · simpa only [mem_singleton_iff] using hz ▸ hqp
    let t := T q
    have H : CommonModes b (fun x => (V q x : ℂ)) z (e q) (t.y z) (t.v z)
        (t.y (e q)) (t.v (e q)) := by
      refine ⟨(t.cy _).continuousOn,(t.cv _).continuousOn,(t.cy _).continuousOn,
        (t.cv _).continuousOn,?_,?_,hwall q z,hwall q (e q)⟩
      all_goals exact fun x _ => ⟨(t.dy _ x).mono Ioi_subset_Ici_self,(t.dv _ x).mono Ioi_subset_Ici_self⟩
    have hr' : t.v (e q) b= -(h q:ℂ)*t.y (e q) b := by
      change (T q).v (e q) b=_
      linear_combination hr
    have pair := full_pairing hb H hr' hne'
    have hd : 0<K q+h q*A q := by positivity
    change _=w q*F q z
    let d : ℂ := ((K q+h q*A q:ℝ):ℂ)
    have hd' : d≠0 := ofReal_ne_zero.mpr hd.ne'
    have clear (m r : ℂ) : m*d*(r/d)=m*r := by field_simp [hd']
    change _ = (((h q:ℂ)^2+(e q:ℂ))*(T q).y (e q) b)*d*
      (((T q).v z b+(h q:ℂ)*(T q).y z b)/d)
    rw [clear]
    rw [add_comm ((T q).v z b)]
    simpa only [J, sourceOverlap, t] using! pair

end ABCFormal.ProfileCap
