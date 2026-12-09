import ABCFormal.ProfileBox

/-! Quantitative linear independence of the pole and threshold profiles in
the well. The estimate holds for arbitrary complex coefficients, including
arbitrary relative phases. -/
noncomputable section
namespace ABCFormal.MovingProbability
open Complex Metric Set Filter MeasureTheory ProfileBox
open scoped Topology Interval

def profileMass (a : ℝ) (k c d : ℂ) :=
  ∫ x : ℝ in (0:ℝ)..a, ‖c*mode k x+d*(x:ℂ)‖^2

private theorem mass_continuous (a : ℝ) :
    Continuous (fun t : ℂ × (ℂ × ℂ) => profileMass a t.1 t.2.1 t.2.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (((continuous_fst.snd.fst).mul (mode_joint.comp (continuous_fst.fst.prodMk continuous_snd))).add
    ((continuous_fst.snd.snd).mul (continuous_ofReal.comp continuous_snd))).norm.pow 2

private theorem mass_at_freq_pos {a : ℝ} (ha : 0<a) (c d : ℂ) (hn : (c,d)≠0) :
    0<profileMass a (freq a) c d := by
  have hf := freq_pos ha
  have hF : (freq a:ℂ)≠0 := ofReal_ne_zero.mpr hf.ne'
  have hfa : (freq a:ℂ)*(a:ℂ)=(Real.pi:ℂ) := by exact_mod_cast freq_mul ha
  have hhalf : (freq a:ℂ)*((a/2:ℝ):ℂ)=(Real.pi:ℂ)/2 := by push_cast; rw [←hfa]; ring
  have he : mode (freq a:ℂ) a = 0 := by rw [mode_eq hF,hfa,Complex.sin_pi,zero_div]
  have hm : mode (freq a:ℂ) (a/2)≠0 := by
    rw [mode_eq hF,hhalf,Complex.sin_pi_div_two]; exact div_ne_zero one_ne_zero hF
  apply intervalIntegral.integral_pos ha
  · exact ((continuous_const.mul (mode_joint.comp (continuous_const.prodMk continuous_id))).add
      (continuous_const.mul continuous_ofReal)).norm.continuousOn.pow 2
  · intro x _; exact sq_nonneg _
  · by_cases hd : d=0
    · have hc : c≠0 := fun h => hn (by simp [h,hd])
      refine ⟨a/2,⟨by linarith,by linarith⟩,?_⟩
      simp only [hd,zero_mul,add_zero]
      exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hc hm))
    · refine ⟨a,⟨ha.le,le_rfl⟩,?_⟩
      simp only [he,mul_zero,zero_add]
      exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hd (ofReal_ne_zero.mpr ha.ne')))

private theorem homogeneity (a : ℝ) (k v c d : ℂ) :
    profileMass a k (v*c) (v*d)=‖v‖^2*profileMass a k c d := by
  have e (x : ℝ) : ‖v*c*mode k x+v*d*(x:ℂ)‖^2=
      ‖v‖^2*‖c*mode k x+d*(x:ℂ)‖^2 := by rw [←mul_pow,←norm_mul]; congr 2; ring
  simp only [profileMass,e,intervalIntegral.integral_const_mul]

/-- In a full momentum neighborhood of the first Dirichlet frequency, the
well probability bounds both scalar amplitudes uniformly over the entire
coefficient plane. -/
theorem coercive {a : ℝ} (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ k in 𝓝 (freq a:ℂ), ∀ c d : ℂ,
      C*(max ‖c‖ ‖d‖)^2≤profileMass a k c d := by
  let S := sphere (0 : ℂ × ℂ) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hn : S.Nonempty := ⟨(1,0),by simp [S,Prod.norm_def]⟩
  have hc := mass_continuous a
  obtain ⟨w,hw,hmin⟩ := hS.exists_isMinOn hn (hc.comp (continuous_const.prodMk
    (continuous_id : Continuous (id : ℂ × ℂ→ℂ × ℂ)))).continuousOn
  let m := profileMass a (freq a) w.1 w.2
  have hwne : w≠0 := fun h => by simp [S,h] at hw
  have hm : 0<m := mass_at_freq_pos ha w.1 w.2 hwne
  have he : ∀ᶠ k in 𝓝 (freq a:ℂ), ∀ u ∈ S, m/2<profileMass a k u.1 u.2 := by
    apply hS.eventually_forall_of_forall_eventually
    intro u hu
    have hg : m≤profileMass a (freq a) u.1 u.2 := hmin hu
    exact (hc.tendsto _).eventually (lt_mem_nhds ((half_lt_self hm).trans_le hg))
  refine ⟨m/2,half_pos hm,?_⟩
  filter_upwards [he] with k hk
  intro c d
  let N := ‖(c,d)‖
  have hN : N=max ‖c‖ ‖d‖ := rfl
  by_cases h : N=0
  · have hcd : (c,d)=0 := norm_eq_zero.mp h
    have hc0 : c=0 := congrArg Prod.fst hcd
    have hd0 : d=0 := congrArg Prod.snd hcd
    simp [hc0,hd0,profileMass]
  have hNr : 0<N := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  have hNc : (N:ℂ)≠0 := ofReal_ne_zero.mpr h
  have hu : (c/(N:ℂ),d/(N:ℂ))∈S := by
    change dist _ _=1
    rw [dist_zero_right,Prod.norm_def,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hNr,max_div_div_right hNr.le,←hN,div_self h]
  have H := mul_le_mul_of_nonneg_left (hk _ hu).le (sq_nonneg N)
  have eqn := homogeneity a k (N:ℂ) (c/(N:ℂ)) (d/(N:ℂ))
  rw [show (N:ℂ)*(c/(N:ℂ))=c by field_simp,show (N:ℂ)*(d/(N:ℂ))=d by field_simp,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hNr] at eqn
  simpa only [←hN,mul_comm (m/2),←eqn] using H

/-- Conversion of a norm-relative wave error into an error for the observable
well probability. This inequality remains valid at a zero norm. -/
theorem probability_error {H : Type*} [NormedAddCommGroup H] {u v : H} {δ : ℝ}
    (hδ : 0≤δ) (h : ‖u-v‖ ≤ δ*‖v‖) :
    |‖u‖^2-‖v‖^2| ≤ δ*(2+δ)*‖v‖^2 := by
  have hh : ‖u‖ ≤ ‖u-v‖+‖v‖ := by simpa using norm_sub_le_norm_sub_add_norm_sub u v 0
  have hd : |‖u‖-‖v‖| ≤ δ*‖v‖ := (abs_norm_sub_norm_le ..).trans h
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
  calc
    _ ≤ (‖u‖+‖v‖)*(δ*‖v‖) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ ((2+δ)*‖v‖)*(δ*‖v‖) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ = _ := by ring

end ABCFormal.MovingProbability
