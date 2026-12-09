import ABCFormal.ProfileCapGreenEvolution

/-! The two scalar preparation estimates and exact real-axis Green
identifications used in the spatial norm theorem. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Complex Set Filter MeasureTheory ProfileBox ProfileEndpoint ProfileTransfer ProfileBasis
open scoped Topology Interval

theorem boxed_energy_high (B : Barrier) :
    ∃ P C : ℝ, 0≤C ∧ ∀ p : ℂ, P≤‖p‖ → |p.im|≤1 →
      ‖p‖^3*‖projection B.a (p^2)‖≤C := by
  let k := freq B.a
  have hk : 0<k := freq_pos B.well_pos
  let L := Real.exp |B.a|
  have hL : 0<L := Real.exp_pos _
  refine ⟨2*(k+1),2*scale B.a*L,(mul_pos (mul_pos (by norm_num) (scale_pos B.well_pos)) hL).le,?_⟩
  intro p hp hpi
  have hp' : 0<‖p‖ := by linarith
  have hmode : ‖p‖*‖mode p B.a‖ ≤ L := by
    rw [mode_eq (norm_pos_iff.mp hp'),norm_div,←mul_div_assoc,mul_div_cancel_left₀ _ hp'.ne']
    apply (Twilight.norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul]
    simpa using mul_le_mul_of_nonneg_right hpi (abs_nonneg B.a)
  have h2 : ‖p‖^2/2 ≤ ‖(k:ℂ)^2-p^2‖ := by
    have ht := norm_sub_norm_le (p^2) ((k:ℂ)^2)
    rw [norm_sub_rev,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
    nlinarith [sq_nonneg (‖p‖-2*k), mul_nonneg (by linarith : 0≤‖p‖-2*k) (by linarith : 0≤‖p‖+2*k)]
  have hJ := congrArg norm (scaled_projection B.a B.well_pos (norm_pos_iff.mp hp'))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos B.well_pos)] at hJ
  have h := mul_le_mul_of_nonneg_right h2 (norm_nonneg (projection B.a (p^2)))
  change _ ≤ ‖(freq B.a:ℂ)^2-p^2‖*_ at h
  rw [hJ] at h
  nlinarith only [mul_le_mul_of_nonneg_left h hp'.le,
    mul_le_mul_of_nonneg_left hmode (scale_pos B.well_pos).le]

def boxedGreenEvolution (B : Barrier) (q x t : ℝ) : ℂ :=
  ∫ E in Ioi (0:ℝ), Complex.exp (-I*(E:ℂ)*t)*
    ((green B.a x (B.jost q) (B.spatialSlope q) (Real.sqrt E:ℂ)-
      green B.a x (B.jost q) (B.spatialSlope q) (-(Real.sqrt E:ℂ)))/(2*(Real.pi:ℂ)*I))

theorem boxedGreenEvolution_eq (B : Barrier) (q x t : ℝ) :
    B.boxedGreenEvolution q x t=fullFourier (fun z => rootEnergy z*B.multiplier q x z) t := by
  let f := neumann B.finite q
  let g := dirichlet B.finite q
  have h0 : ProfileEndpoint.jost f g B.a B.d 0≠0 := by
    change B.jost q 0≠0; rw [B.jost_zero]; exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with E hE
  have hroot : (Real.sqrt E:ℂ)=rootEnergy (E:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (le_of_lt hE),rootEnergy];push_cast;rfl
  have hs : (Real.sqrt E:ℂ)^2=(E:ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hE)
  have hδ := real_axis_nonzero f g B.width_pos.le (neumann_initial B.finite q) (dirichlet_initial B.finite q) h0 (le_of_lt hE)
  have hj := ProfileEndpoint.physical_jump f g B.width_pos.le (neumann_initial B.finite q)
    (dirichlet_initial B.finite q) x (Real.sqrt E:ℂ) (hs ▸ hδ)
  change (green B.a x (B.jost q) (B.spatialSlope q) (Real.sqrt E:ℂ)-
    green B.a x (B.jost q) (B.spatialSlope q) (-(Real.sqrt E:ℂ)))/(2*(Real.pi:ℂ)*I)=
    (Real.sqrt E:ℂ)*B.multiplier q x ((Real.sqrt E:ℂ)^2) at hj
  rw [hs] at hj
  exact congrArg (fun z : ℂ => Complex.exp (-I*(E:ℂ)*t)*z) (hj.trans (by rw [hroot]))

end ABCFormal.ProfileModel.Barrier
