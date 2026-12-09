import ABCFormal.ProfileActionRay
import ABCFormal.ProfileCapWeighted

/-! The full exterior contribution of a capped preparation has integrable
high-energy decay, by the exact Lagrange boundary identity. -/
noncomputable section
namespace ABCFormal.ProfileEndpoint
open Set Filter Complex MeasureTheory ProfileTransfer ProfileBox ProfileCap
open scoped Topology Interval
variable {V : ℝ→ℝ} (f g : Column V)

def sourceDensity (a d x : ℝ) (J : ℂ→ℂ) (z : ℂ) :=
  Square.well 0 x z * J z / ((Real.pi:ℂ)*delta f g a d z)

theorem source_uniform_high {a d : ℝ} (ha : 0≤a) (hd : 0≤d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (hV : FiniteProfile V) (b : ℝ) {J : ℂ→ℂ}
    (hh : ∃ P B : ℝ, 0≤B ∧ ∀ p : ℂ, P≤‖p‖ → |p.im|≤1 →
      ‖p‖^3*‖J (p^2)‖≤B) :
    ∃ X C : ℝ, 1≤X ∧ 0≤C ∧ ∀ z : ℂ, X≤z.re → |z.im|≤1 →
      delta f g a d z≠0 ∧ ∀ x : ℝ, |x|≤b →
      ‖rootEnergy z*sourceDensity f g a d x J z‖*(Real.sqrt z.re)^3≤C := by
  obtain ⟨P,K,hP,hK,H⟩ := high_transfer f g ha hd hf hg (profile_bounded hV d)
  obtain ⟨R,B,hB,hJ⟩ := hh
  let L := max P R
  have hL : 1≤L := hP.trans (le_max_left ..)
  refine ⟨L^2,Real.exp b*B/(Real.pi*(1/K)^2),by nlinarith [sq_nonneg (L-1)],by positivity,?_⟩
  intro z hz hi
  let p := rootEnergy z
  obtain ⟨hsq,hsp,hpN,hpi⟩ := Compact.high_energy_root hL hz hi
  change p^2=z at hsq
  have hn : 0<‖p‖ := zero_lt_one.trans_le (hL.trans hpN)
  have ho := hJ p ((le_max_right ..).trans hpN) hpi
  have hpN' := (le_max_left P R).trans hpN
  have hδ : (1/K)^2≤‖delta f g a d z‖ := by
    rw [←hsq,←pair,norm_mul,pow_two]
    exact mul_le_mul (H p hpi hpN').2 (H (-p) (by simpa using hpi) (by simpa using hpN')).2
      (by positivity) (norm_nonneg _)
  refine ⟨norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0<(1/K)^2) hδ),?_⟩
  intro x hx
  have hs : ‖p‖*‖mode p x‖≤Real.exp |x| := by
    rw [mode_eq (norm_pos_iff.mp hn),norm_div,←mul_div_assoc,mul_div_cancel_left₀ _ hn.ne']
    apply (Twilight.norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul]
    simpa using mul_le_mul_of_nonneg_right hpi (abs_nonneg x)
  change ‖p*sourceDensity f g a d x J z‖*_ ≤ _
  rw [sourceDensity,norm_mul,norm_div,norm_mul,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le,←hsq,mode_energy]
  have hm := mul_le_mul (hs.trans (Real.exp_le_exp.mpr hx)) ho (mul_nonneg (pow_nonneg hn.le _) (norm_nonneg _)) (Real.exp_pos _).le
  calc
    _ ≤ (‖p‖*‖mode p x‖*(‖p‖^3*‖J (p^2)‖))/(Real.pi*‖delta f g a d (p^2)‖) := by
      calc
        _ ≤ ‖p‖*(‖mode p x‖*‖J (p^2)‖/(Real.pi*‖delta f g a d (p^2)‖))*‖p‖^3 :=
          mul_le_mul_of_nonneg_left (by simpa only [hsq] using pow_le_pow_left₀ (Real.sqrt_nonneg z.re) hsp 3)
            (by positivity)
        _ = _ := by ring
    _ ≤ _ := div_le_div₀ (by positivity) hm (by positivity)
      (mul_le_mul_of_nonneg_left (by simpa [hsq] using hδ) Real.pi_pos.le)

theorem source_full_fourier {a d : ℝ} (ha : 0≤a) (hd : 0≤d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (hV : FiniteProfile V) (h0 : jost f g a d 0≠0) (x : ℝ) {J : ℂ→ℂ}
    (han : ∀ z : ℂ, 0≤z.re → AnalyticAt ℂ J z)
    (hh : ∃ P B : ℝ, 0≤B ∧ ∀ p : ℂ, P≤‖p‖ → |p.im|≤1 →
      ‖p‖^3*‖J (p^2)‖≤B) :
    Tendsto (fun t:ℝ => t^(3/2:ℝ) • fullFourier
      (fun z => rootEnergy z*sourceDensity f g a d x J z) t) atTop
      (𝓝 (fourierLead (sourceDensity f g a d x J 0))) := by
  apply full_from_high f g hd hf hg h0
  · intro z hz hdel
    exact ((Square.well_analytic 0 x z).mul (han z hz)).div
      (analyticAt_const.mul (delta_analytic f g a d z))
      (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hdel)
  obtain ⟨X,C,hX,hC,H⟩ := source_uniform_high f g ha hd hf hg hV |x| hh
  exact ⟨X,C,hX,hC,fun z hz hi => ⟨(H z hz hi).1,(H z hz hi).2 x le_rfl⟩⟩

/-- The cap source identity is used only at high energy. It gives a fourth
inverse power of momentum and hence also the third-power bound sufficient
for the Fourier integral. -/
theorem cap_source_high {a d : ℝ} (ha : 0≤a) (hd : 0≤d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (hV : FiniteProfile V) {e h W : ℂ} {J : ℂ→ℂ}
    (matching : ∀ z, h^2+z≠0 → (e-z)*(h^2+z)*J z =
      W * (h*exitY f g a d z+exitD f g a d z)) :
    ∃ P B : ℝ, 0≤B ∧ ∀ p : ℂ, P≤‖p‖ → |p.im|≤1 → ‖p‖^3*‖J (p^2)‖≤B := by
  obtain ⟨P,K,hP,hK,H⟩ := high_transfer f g ha hd hf hg (profile_bounded hV d)
  refine ⟨P+2*‖e‖+2*‖h^2‖,4*‖W‖*(‖h‖*K+K),by positivity,?_⟩
  intro p hp hi
  have hn : P≤‖p‖ := by linarith [norm_nonneg e,norm_nonneg (h^2)]
  have h1 := hP.trans hn
  have hh3 : ‖p‖^3≤‖p‖^4 := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg p) 3)
  have h2 : ‖p‖≤‖p‖^2 := by nlinarith [sq_nonneg (‖p‖-1)]
  have he1 : ‖p‖^2/2 ≤ ‖e-p^2‖ := by
    have hx := norm_sub_norm_le (p^2) e
    rw [norm_sub_rev,norm_pow] at hx
    linarith [norm_nonneg (h^2)]
  have he2 : ‖p‖^2/2 ≤ ‖h^2+p^2‖ := by
    have hx := norm_sub_norm_le (p^2) (-(h^2))
    rw [sub_neg_eq_add,norm_pow,norm_neg,add_comm] at hx
    linarith [norm_nonneg e]
  have hpn : 0<‖p‖ := by linarith
  have hnon : h^2+p^2 ≠ 0 := norm_pos_iff.mp ((half_pos (sq_pos_of_pos hpn)).trans_le he2)
  have heq := congrArg norm (matching (p^2) hnon)
  simp only [norm_mul] at heq
  obtain ⟨hu,hv⟩ := (H p hi hn).1 d (right_mem_Icc.mpr hd)
  have hu' : ‖exitY f g a d (p^2)‖≤K := by
    nlinarith only [hu,mul_le_mul_of_nonneg_right h1 (norm_nonneg (exitY f g a d (p^2)))]
  have hnum : ‖h*exitY f g a d (p^2)+exitD f g a d (p^2)‖ ≤ ‖h‖*K+K := by
    apply (norm_add_le ..).trans
    rw [norm_mul];exact add_le_add (mul_le_mul_of_nonneg_left hu' (norm_nonneg _)) hv
  have hlow := mul_le_mul_of_nonneg_right (mul_le_mul he1 he2
    (by positivity) (norm_nonneg _)) (norm_nonneg (J (p^2)))
  rw [heq] at hlow
  nlinarith only [hlow,mul_le_mul_of_nonneg_left hnum (norm_nonneg W),
    mul_le_mul_of_nonneg_right hh3 (norm_nonneg (J (p^2)))]

end ABCFormal.ProfileEndpoint
