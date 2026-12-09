import ABCFormal.ProfileIdentification
import ABCFormal.ProfilePoleCapModel

/-! Threshold regularity at every fixed height, including q=0. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open ProfileTransfer ProfileBasis ProfilePoleCap Set Filter Complex
open scoped Topology Interval
variable (B : Barrier)
theorem threshold_wall_pos (q : ℝ) : 0<B.Fzero q := by
  let H := B.finite
  have hp := positive_monotone B.finite B.nonneg q
  have hd : B.d∈Icc 0 B.d := ⟨B.width_pos.le,le_rfl⟩
  have h0 : (0:ℝ)∈Icc 0 B.d := ⟨le_rfl,B.width_pos.le⟩
  have hen (x : ℝ) : n H q 0 x=c H q x := by simp [n,c]
  have hn : ∀ x ∈ Icc 0 B.d, 0<n H q 0 x := fun x hx => hen x ▸ zero_lt_one.trans_le (hp.1 x hx)
  have hc := cap_barrier_positive (h:=0)
    (Complex.continuous_re.comp ((neumann H q).cy ((0:ℂ)^2)))
    (Complex.continuous_re.comp ((dirichlet H q).cy ((0:ℂ)^2)))
    (fun x _ => Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x
      (((neumann H q).dy ((0:ℂ)^2) x).mono Ioi_subset_Ici_self))
    (fun x _ => Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x
      (((dirichlet H q).dy ((0:ℂ)^2) x).mono Ioi_subset_Ici_self))
    (fun x hx => real_det H q 0 hx.1) hn (by simpa [v] using! hp.2.1 B.d hd) h0
  have hj : 0 < ((dirichlet H q).v 0 B.d).re := by
    simpa [capLeft,n,s,ds,(neumann_initial H q 0).1,(dirichlet_initial H q 0).1] using hc
  exact add_pos_of_pos_of_nonneg (by simpa [transfer,entries,H] using hj)
    (mul_nonneg B.well_pos.le (hp.2.1 B.d hd))

end ABCFormal.ProfileModel.Barrier
