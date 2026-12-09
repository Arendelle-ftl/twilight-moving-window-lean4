import ABCFormal.ProfileEnergyLimits

/-! Reduction of order through the same finite-jump IVP controls the sine
column at moving complex energies without an additional geometric assumption. -/
noncomputable section
namespace ABCFormal.ProfileEnergy
open Filter Set MeasureTheory
open scoped Topology Interval

structure Companion (V : ℝ → ℝ) (z : ℂ) (D : ℝ) (s k : ℝ → ℂ) : Prop where
  s_cont : Continuous s
  k_cont : Continuous k
  s_zero : s 0=0
  k_zero : k 0=1
  right : ∀ x∈Ioo 0 D, HasDerivWithinAt s (k x) (Ioi x) x ∧
    HasDerivWithinAt k (((V x:ℂ)-z)*s x) (Ioi x) x

namespace Companion
variable {V : ℝ → ℝ} {z : ℂ} {D : ℝ} {c v : ℝ → ℝ} {w j s k : ℝ → ℂ}
    (h : Pair V z D c v w j) (H : Companion V z D s k)
include h H

theorem det {x : ℝ} (hx : x∈Icc 0 D) : w x*k x-s x*j x=1 := by
  let W := fun t => w t*k t-s t*j t
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f:=W)
    (f':=fun _ => (0:ℂ)) hx.1 ((h.w_cont.mul H.k_cont).sub (H.s_cont.mul h.j_cont)).continuousOn
    (fun t ht => by
      have ht' : t ∈ Ioo 0 D := ⟨ht.1,ht.2.trans_le hx.2⟩
      obtain ⟨hw,hj⟩ := h.complex_right t ht'
      obtain ⟨hs,hk⟩ := H.right t ht'
      exact ((hw.mul hk).sub (hs.mul hj)).congr_deriv (by ring)) intervalIntegrable_const
  simpa [W,H.k_zero,H.s_zero,h.w_zero,h.j_zero,sub_eq_zero] using he.symm

set_option maxHeartbeats 1000000 in
theorem reduction {x : ℝ} (hx : x ∈ Icc 0 D) (hn : ∀ t ∈ Icc 0 x, w t ≠ 0) :
    s x / w x = ∫ t in (0:ℝ)..x, (w t)⁻¹^2 := by
  have hsub : Icc 0 x ⊆ Icc 0 D := Icc_subset_Icc_right hx.2
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f:=fun t => s t/w t) (f':=fun t => (w t)⁻¹^2) hx.1
    (H.s_cont.continuousOn.div h.w_cont.continuousOn hn)
    (fun t ht => by
      have ht' : t∈Ioo 0 D := ⟨ht.1,ht.2.trans_le hx.2⟩
      apply (((H.right t ht').1).div (h.complex_right t ht').1 (hn t (Ioo_subset_Icc_self ht))).congr_deriv
      have hh := H.det h (hsub (Ioo_subset_Icc_self ht))
      rw [mul_comm (k t),hh]; simp [inv_pow])
    (((h.w_cont.continuousOn.inv₀ hn).pow 2).intervalIntegrable_of_Icc hx.1)
  simpa [H.s_zero,h.w_zero] using he.symm

theorem reduction_bound (hD : 0 ≤ D) (hp : ∀ t∈Icc 0 D, 0<c t)
    (hn : ∀ t∈Icc 0 D, ‖Pair.ratio w c t-1‖ < 1/2) :
    ‖s D / w D‖ ≤ 4 * ∫ t in (0:ℝ)..D, (c t)⁻¹^2 := by
  have hhalf (t : ℝ) (ht : t∈Icc 0 D) : c t/2 < ‖w t‖ := by
    have h1 := norm_sub_norm_le (1:ℂ) (Pair.ratio w c t)
    rw [norm_one,norm_sub_rev] at h1
    have h2 := hn t ht
    have h3 : (1/2:ℝ) < ‖Pair.ratio w c t‖ := by linarith
    simp only [Pair.ratio,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp t ht)] at h3
    linarith [(lt_div_iff₀ (hp t ht)).mp h3]
  have hN (t : ℝ) (ht : t∈Icc 0 D) : w t ≠ 0 := norm_pos_iff.mp ((half_pos (hp t ht)).trans (hhalf t ht))
  rw [H.reduction h (right_mem_Icc.mpr hD) hN,← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.norm_integral_le_integral_norm hD).trans
  apply intervalIntegral.integral_mono_on hD
    (((h.w_cont.continuousOn.inv₀ hN).pow 2).norm.intervalIntegrable_of_Icc hD)
    ((continuousOn_const.mul ((h.c_cont.continuousOn.inv₀ (fun t ht => (hp t ht).ne')).pow 2)).intervalIntegrable_of_Icc hD)
  intro t ht
  change ‖(w t)⁻¹ ^ 2‖ ≤ 4 * (c t)⁻¹ ^ 2
  rw [norm_pow,norm_inv]
  have h1 := hp t ht
  have h2 := hhalf t ht
  have h3 : (0:ℝ)<‖w t‖ := (half_pos h1).trans h2
  have h4 : ‖w t‖⁻¹ ≤ 2*(c t)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div,div_le_div_iff₀ h3 h1]
    linarith
  nlinarith [pow_le_pow_left₀ (inv_nonneg.mpr h3.le) h4 2]
end Companion

/-- Both independent columns of a genuine Cauchy evolution have l.u. limits;
in particular the second-column slope divided by the terminal zero-energy
slope tends to zero. The proof does not invoke a reversed-profile theorem. -/
theorem four_paths {D : ℝ} (hD : 0≤D)
    {V c v : ℝ → ℝ → ℝ} {w j s k : ℝ → ℂ → ℝ → ℂ}
    (h : ∀ q z, Pair (V q) z D (c q) (v q) (w q z) (j q z))
    (H : ∀ q z, Companion (V q) z D (s q z) (k q z))
    (hp : ∀ q x, x∈Icc 0 D → 0<c q x)
    (hm : ∀ q, MonotoneOn (c q) (Icc 0 D))
    (hg : ∀ u ∈ Icc 0 D, ∀ t ∈ Icc 0 D, u<t →
      Tendsto (fun q => c q u/c q t) atTop (𝓝 0))
    (hedge : Tendsto (fun q => c q D/v q D) atTop (𝓝 0))
    (hv : ∀ᶠ q in atTop, v q D ≠ 0)
    (hK : Tendsto (fun q => v q D) atTop atTop)
    {Z : ℝ → ℂ} {z : ℂ} (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun q => w q (Z q) D/(v q D:ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun q => s q (Z q) D/(v q D:ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun q => j q (Z q) D/(v q D:ℂ)) atTop (𝓝 1) ∧
    Tendsto (fun q => k q (Z q) D/(v q D:ℂ)) atTop (𝓝 0) := by
  let R := ‖z‖+1
  have hR : 0≤R := by dsimp [R]; positivity
  have hzR : ∀ᶠ q in atTop, ‖Z q‖ ≤ R := hz.norm.eventually_le_const (by dsimp [R];linarith)
  have hu : ∀ᶠ q in atTop, ∀ x∈Icc 0 D, ‖Pair.ratio (w q (Z q)) (c q) x-1‖ < 1/2 := by
    filter_upwards [uniform_energy hD h hp hm hg R (1/2) (by norm_num),hzR] with q hq hqp
    exact fun x hx => (hq _ hqp x hx).1
  have hI := inverse_mass hD (fun q => (h q 0).c_cont) (fun q => (h q 0).c_zero) hp hm hg
  have hs : Tendsto (fun q => s q (Z q) D/w q (Z q) D) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hI.const_mul 4)
    filter_upwards [hu] with q hq
    simpa only [inv_pow] using (H q (Z q)).reduction_bound (h q (Z q)) hD (hp q) hq
  have hge : ∀ᶠ q in atTop, 1/2 < ‖w q (Z q) D‖ := by
    filter_upwards [hu] with q hq
    have h1 := norm_sub_norm_le (1:ℂ) (Pair.ratio (w q (Z q)) (c q) D)
    rw [norm_one,norm_sub_rev] at h1
    have h2 := hq D (right_mem_Icc.mpr hD)
    have h3 : (1/2:ℝ)<‖Pair.ratio (w q (Z q)) (c q) D‖ := by linarith
    have h4 := hp q D (right_mem_Icc.mpr hD)
    simp only [Pair.ratio,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h4] at h3
    have h5 := hm q (left_mem_Icc.mpr hD) (right_mem_Icc.mpr hD) hD
    rw [(h q 0).c_zero] at h5
    linarith [(lt_div_iff₀ h4).mp h3]
  obtain ⟨hw,hj⟩ := neumann_path hD h hp hm hg hedge hv hz
  have herr : Tendsto (fun q => 1/(w q (Z q) D*(v q D:ℂ))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop hK : Tendsto (fun q => 2/v q D) atTop (𝓝 0))
    filter_upwards [hge,hK.eventually_gt_atTop 0] with q hg hvq
    rw [norm_div,norm_mul,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hvq]
    have hn : 0 < ‖w q (Z q) D‖ := lt_trans (by norm_num) hg
    rw [div_le_div_iff₀ (mul_pos hn hvq) hvq]
    nlinarith [mul_le_mul_of_nonneg_right hg.le hvq.le]
  refine ⟨hw,?_,hj,?_⟩
  · have hh := hs.mul hw
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hge] with q hq
    have hn : w q (Z q) D ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hq)
    field_simp [hn]
  · have hh := (hs.mul hj).add herr
    simp only [zero_mul,add_zero] at hh
    apply hh.congr'
    filter_upwards [hv,hge] with q hq hq'
    have hn : w q (Z q) D ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hq')
    have hdet := (H q (Z q)).det (h q (Z q)) (right_mem_Icc.mpr hD)
    field_simp [Complex.ofReal_ne_zero.mpr hq,hn]
    linear_combination -hdet
end ABCFormal.ProfileEnergy
