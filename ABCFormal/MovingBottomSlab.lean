import ABCFormal.MovingBottom
import ABCFormal.ProfileStrongInputs

noncomputable section
namespace ABCFormal.MovingBottom
open Set Filter Complex MeasureTheory ProfileBox ProfileBasis ProfileTransfer ProfileEndpoint
open ProfileModel ProfileModel.Barrier ProfileCap ProfilePoleCap
open scoped Topology Interval

theorem polynomial_le_transfer (B : Barrier) (n : ℕ) :
    ∀ᶠ q : ℝ in atTop, q^n ≤ B.K q := by
  have h := (isLittleO_pow_exp_pos_mul_atTop n (half_pos B.length_pos)).bound zero_lt_one
  filter_upwards [h,B.log_transfer.eventually_const_lt (show (1/2:ℝ)<1 by norm_num),
    B.K_top.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with q hq hl hK hp
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_nonneg (pow_nonneg hp.le n),one_mul] at hq
  apply hq.trans
  rw [← Real.exp_log hK]
  apply Real.exp_le_exp.mpr
  have hs := (lt_div_iff₀ (mul_pos hp B.length_pos)).mp hl
  linarith

/-- Free well factors are bounded uniformly over the entire displaced ray,
whereas the boxed projection is integrable at high energy. -/
theorem free_factors (B : Barrier) (R₀ : ℝ) :
    ∃ R C : ℝ, 1≤R ∧ R₀≤R ∧ 1≤C ∧
    ∀ z : ℂ, 0≤z.re → |z.im|≤1 → ∀ x∈Icc 0 B.a,
      ‖rootEnergy z*Square.well 0 x z‖≤C ∧ ‖Square.well 0 x z‖≤C ∧
      ‖projection B.a z‖≤C*majorant R z.re := by
  obtain ⟨P,C₀,hC₀,hP⟩ := B.boxed_energy_high
  let L := max 1 P
  have hL : 1≤L := le_max_left ..
  let R := max (max 1 R₀) (L^2)
  let Q := Icc (0:ℝ) R ×ℂ Icc (-1:ℝ) 1
  have hQ : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  let D := Icc (0:ℝ) B.a ×ˢ Q
  have hD : IsCompact D := isCompact_Icc.prod hQ
  have hwell : Continuous (fun u : ℝ × ℂ => Square.well 0 u.1 u.2) :=
    (CapWave.well_joint 0).1.comp (continuous_snd.prodMk continuous_fst)
  have hroot : ContinuousOn (fun u : ℝ × ℂ => rootEnergy u.2) D := fun u hu =>
    ((rootEnergy_regular (z:=u.2) hu.2.1.1).comp continuous_snd.continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn (hroot.mul hwell.continuousOn)
  obtain ⟨N,hN⟩ := hD.exists_bound_of_continuousOn hwell.continuousOn
  obtain ⟨J,hJ⟩ := hQ.exists_bound_of_continuousOn (f:= projection B.a)
    (fun z _ => (projection_analytic B.well_pos.le z).continuousAt.continuousWithinAt)
  let C := max (max (max 1 C₀) (Real.exp B.a)) (max (max M N) J)
  have hC1 : 1≤C := (le_max_left ..).trans ((le_max_left ..).trans (le_max_left ..))
  have hCC : C₀≤C := (le_max_right ..).trans ((le_max_left ..).trans (le_max_left ..))
  have hCe : Real.exp B.a ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hCM : M≤C := (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))
  have hCN : N≤C := (le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..))
  have hCJ : J≤C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨R,C,(le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..),hC1,?_⟩
  intro z hz hi x hx
  by_cases hzR : z.re ≤ R
  · have hzQ : z∈Q := ⟨⟨hz,hzR⟩,abs_le.mp hi⟩
    rw [majorant,ite_eq_left hzR,mul_one]
    exact ⟨(hM (x,z) ⟨hx,hzQ⟩).trans hCM,(hN (x,z) ⟨hx,hzQ⟩).trans hCN,(hJ z hzQ).trans hCJ⟩
  let p := rootEnergy z
  obtain ⟨hsq,hsp,hpn,hpi⟩ := Compact.high_energy_root hL ((le_max_right ..).trans (le_of_not_ge hzR)) hi
  change p^2=z at hsq
  have hp1 : 1≤‖p‖ := hL.trans hpn
  have hp : p≠0 := norm_pos_iff.mp (zero_lt_one.trans_le hp1)
  have prod : ‖p*Square.well 0 x z‖ ≤ C := by
    rw [←hsq,mode_energy,mode_eq hp,mul_div_cancel₀ _ hp]
    refine (Twilight.norm_sin_le_exp_abs_im _).trans ((Real.exp_le_exp.mpr ?_).trans hCe)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left hx.1 hpi).trans hx.2
  refine ⟨prod,?_,?_⟩
  · rw [norm_mul] at prod
    exact (le_mul_of_one_le_left (norm_nonneg _) hp1).trans prod
  have h := hP p ((le_max_right ..).trans hpn) hpi
  rw [hsq] at h
  have he : (Real.sqrt z.re)^3=z.re^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hz];congr 1;norm_num
  have hzpos : 0<z.re := lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le hL))
    ((le_max_right ..).trans (le_of_not_ge hzR))
  rw [majorant,ite_eq_right hzR,Real.rpow_neg hz,←div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hzpos _)).mpr
  rw [←he,mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsp _) (norm_nonneg _)).trans
    (h.trans hCC)

theorem cap_denominator {R e h δ : ℝ} (hR : 1≤R) (he : 2*e ≤ R) (hh : 1≤h) (hδ : 0<δ)
    {z : ℂ} (hz : 0≤z.re) (hi : z.im = -δ) :
    ‖(((e:ℂ)-z)*((h:ℂ)^2+z))⁻¹‖ ≤ (2+1/δ)*majorant R z.re := by
  have hd : δ ≤ ‖(e:ℂ)-z‖ := by
    have hx := Complex.abs_im_le_norm ((e:ℂ)-z)
    simpa [hi,abs_of_pos hδ] using hx
  have hden : h^2+z.re ≤ ‖(h:ℂ)^2+z‖ := by
    rw [←Complex.ofReal_pow]
    exact Complex.re_le_norm ((h^2:ℝ)+z)
  have hh1 : 1≤‖(h:ℂ)^2+z‖ := by nlinarith [sq_nonneg (h-1)]
  rw [norm_inv,norm_mul]
  by_cases hr : z.re≤R
  · rw [majorant,ite_eq_left hr,mul_one]
    apply le_trans _ (show 1/δ ≤ 2+1/δ by linarith)
    rw [one_div]
    apply inv_anti₀ hδ
    exact hd.trans (le_mul_of_one_le_right (norm_nonneg _) hh1)
  rw [majorant,ite_eq_right hr,Real.rpow_neg hz,←div_eq_mul_inv]
  have hre : 1≤z.re := hR.trans (le_of_not_ge hr)
  have hz' := zero_lt_one.trans_le hre
  have hhalf : z.re/2 ≤ ‖(e:ℂ)-z‖ := by
    have hx := Complex.abs_re_le_norm ((e:ℂ)-z)
    simp only [Complex.sub_re,Complex.ofReal_re] at hx
    linarith [neg_le_abs (e-z.re),le_of_not_ge hr]
  have hmul : z.re/2*z.re ≤ ‖(e:ℂ)-z‖*‖(h:ℂ)^2+z‖ := mul_le_mul hhalf
    (by linarith [sq_nonneg h]) hz (norm_nonneg _)
  have hpow : z.re^(3/2:ℝ) ≤ z.re^2 := by
    calc _ ≤ z.re^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hre (by norm_num)
         _ = _ := by norm_cast
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hz' _)).mpr
  rw [mul_comm,←div_eq_mul_inv]
  apply (div_le_iff₀ (mul_pos (hδ.trans_le hd) (zero_lt_one.trans_le hh1))).mpr
  have h2 : 2≤2+1/δ := by linarith [one_div_pos.mpr hδ]
  calc _ ≤ z.re^2 := hpow
       _ ≤ 2*(‖(e:ℂ)-z‖*‖(h:ℂ)^2+z‖) := by linarith only [hmul]
       _ ≤ _ := mul_le_mul_of_nonneg_right h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end ABCFormal.MovingBottom
