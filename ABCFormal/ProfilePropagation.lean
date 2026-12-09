import ABCFormal.ProfileBasis
import ABCFormal.ProfileEnergyCompanion
import ABCFormal.ProfileTerminal

/-! The normalized four-entry transfer limit follows directly from the
shape, support and finite-jump regularity of a fixed barrier. -/
noncomputable section

namespace ABCFormal.ProfilePropagation
open ProfileTransfer ProfileBasis Filter Set
open scoped Topology Interval
variable {U : ℝ → ℝ} (h : FiniteProfile U) {D : ℝ} (hD : 0<D)
variable (hU : ∀ x ∈ Icc 0 D, 0≤U x)
variable (mass : ∀ s t : ℝ, 0≤s → s<t → t≤D → 0<∫ x in s..t, U x)

theorem neumann_pair (q : ℝ) (z : ℂ) :
    ProfileEnergy.Pair (fun x => q^2*U x) z D (c h q) (v h q)
      ((neumann h q).y z) ((neumann h q).v z) where
  c_cont := continuous_c h q
  v_cont := continuous_v h q
  w_cont := (neumann h q).cy z
  j_cont := (neumann h q).cv z
  c_zero := c_zero h q
  v_zero := v_zero h q
  w_zero := (neumann_initial h q z).1
  j_zero := (neumann_initial h q z).2
  real_right x _ := ⟨(c_right h q x).mono Ioi_subset_Ici_self,
    (v_right h q x).mono Ioi_subset_Ici_self⟩
  complex_right x _ := ⟨((neumann h q).dy z x).mono Ioi_subset_Ici_self,
    ((neumann h q).dv z x).mono Ioi_subset_Ici_self⟩

theorem dirichlet_companion (q : ℝ) (z : ℂ) : ProfileEnergy.Companion (fun x => q^2*U x) z D
    ((dirichlet h q).y z) ((dirichlet h q).v z) where
  s_cont := (dirichlet h q).cy z
  k_cont := (dirichlet h q).cv z
  s_zero := (dirichlet_initial h q z).1
  k_zero := (dirichlet_initial h q z).2
  right x _ := ⟨((dirichlet h q).dy z x).mono Ioi_subset_Ici_self,
    ((dirichlet h q).dv z x).mono Ioi_subset_Ici_self⟩

include hD hU mass

theorem slope_atTop : Tendsto (fun q => v h q D) atTop atTop := by
  have hi := mass 0 D le_rfl hD le_rfl
  have ht := ((tendsto_pow_atTop (n:=2) (by decide)) : Tendsto (fun q : ℝ => q^2) atTop atTop).atTop_mul_const hi
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards with q
  simpa [c_zero,v_zero] using slope_gain h hU q (s:=0) (t:=D) le_rfl hD.le le_rfl

/-- The four-entry transfer theorem specialized to the actual columns, with
no transfer, logarithmic, WKB, or spectral asymptotic in the hypotheses. -/
theorem actual_asymptotic (J : Set ℂ) :
    ProfilePole.AsymptoticTransfer (entries (neumann h) (dirichlet h) D) J
      (fun q => v h q D) := by
  have full (p : ℂ) (P : ℝ→ℂ) (hP : Tendsto P atTop (𝓝 p)) :=
    ProfileEnergy.four_paths hD.le (neumann_pair (D:=D) h) (dirichlet_companion h)
      (fun q x hx => zero_lt_one.trans_le ((positive_monotone h hU q).1 x hx))
      (fun q => (positive_monotone h hU q).2.2.1)
      (fun _ hu _ ht hut => ratio_tendsto h hU mass hu.1 hut ht.2)
      (ProfileTerminal.terminal_inverse_impedance h hD hU mass)
      ((slope_atTop h hD hU mass).eventually_gt_atTop 0 |>.mono fun _ hv => hv.ne')
      (slope_atTop h hD hU mass) (hP.pow 2)
  exact ⟨fun p _ P hP => (full p P hP).1,fun p _ P hP => (full p P hP).2.1,
    fun p _ P hP => (full p P hP).2.2.1,fun p _ P hP => (full p P hP).2.2.2⟩

end ABCFormal.ProfilePropagation
