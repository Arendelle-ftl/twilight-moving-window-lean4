import ABCFormal.CrestAveraging
import ABCFormal.PoschlGammaPhase

/-! Averaging the Euler phase produces the same gamma factor for the crest
value and its first Euler moment, also for momentum varying with height. -/

noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Complex
open scoped Topology

def normalizedPhase (P : ℝ → ℂ) (q : ℝ) (n : ℕ) :=
  (q:ℂ)^(-(I*P q))*phaseProduct (P q) n

private theorem recenter (q : ℝ) (n : ℕ) (z : ℂ) (hq : 0<q) (hn : 0<n) :
    (((n:ℝ)/q:ℝ):ℂ)^z*(n:ℂ)^(-z)=(q:ℂ)^(-z) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnC : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hnR hq).ne'),
    Complex.cpow_def_of_ne_zero hnC,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
    ← Complex.exp_add, ← Complex.ofReal_log (div_pos hnR hq).le,
    ← Complex.ofReal_log hq.le, Real.log_div hnR.ne' hq.ne', Complex.ofReal_sub]
  have hlog : Complex.log (n:ℂ) = (Real.log (n:ℝ):ℂ) := by simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hnR.le).symm
  rw [hlog]
  congr 1
  ring

private theorem phase_center {P : ℝ → ℂ} {p : ℂ} (hp : ‖p‖<1/2) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun s : ℝ × ℕ => normalizedPhase P s.1 s.2) crestCenter (𝓝 (Complex.Gamma (1-I*p))) := by
  have h := phase_gamma_path hp (hP.comp crestCenter_height) crestCenter_index
  have hratio : Tendsto (fun s : ℝ × ℕ => (((s.2:ℝ)/s.1:ℝ):ℂ)) crestCenter (𝓝 1) := by
    simpa only [Function.comp_def,Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp crestCenter_ratio
  have hpow := hratio.cpow ((hP.comp crestCenter_height).const_mul I) Complex.one_mem_slitPlane
  have hl := hpow.mul h
  rw [Complex.one_cpow,one_mul] at hl
  apply hl.congr'
  filter_upwards [crestCenter_height.eventually_gt_atTop 0, crestCenter_index.eventually_gt_atTop 0] with s hq hn
  change (((s.2:ℝ)/s.1:ℝ):ℂ)^(I*P s.1) * ((s.2:ℂ)^(-(I*P s.1))*phaseProduct (P s.1) s.2) = _
  rw [← mul_assoc, recenter s.1 s.2 (I*P s.1) hq hn]
  rfl

private theorem phase_poly {P : ℝ → ℂ} {p : ℂ} (hp : ‖p‖<1/2) (hP : Tendsto P atTop (𝓝 p)) :
    ∀ᶠ q : ℝ in atTop, ∀ n : ℕ, ‖normalizedPhase P q n‖ ≤ ((n:ℝ)+q+1)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),hP.norm.eventually_le_const hp] with q hq hpn
  intro n
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hre : (-(I*P q)).re ≤ 1 := by
    simp only [Complex.neg_re,Complex.mul_re,Complex.I_re,zero_mul,Complex.I_im,one_mul,
      zero_sub,neg_neg]
    linarith [Complex.im_le_norm (P q)]
  have hpow : q^(-(I*P q)).re ≤ q := by simpa using Real.rpow_le_rpow_of_exponent_le hq hre
  simp only [normalizedPhase,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hqp]
  have hn := Nat.cast_nonneg (α:=ℝ) n
  calc
    _ ≤ q*((n:ℝ)+1) := mul_le_mul hpow (phase_product_norm_le hpn n) (norm_nonneg _) hqp.le
    _ ≤ ((n:ℝ)+q+1)^2 := by nlinarith [sq_nonneg (n:ℝ),sq_nonneg q,mul_nonneg hn hqp.le]

theorem crest_average_normalized_phase {P : ℝ → ℂ} {p : ℂ} (hp : ‖p‖<1/2) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (crestAverage (normalizedPhase P)) atTop (𝓝 (Complex.Gamma (1-I*p))) := by
  apply crest_average_of_concentration (C:=1) (by norm_num) 2 _ (phase_center hp hP)
  simpa only [one_mul] using phase_poly hp hP

theorem crest_average_normalized_moment {P : ℝ → ℂ} {p : ℂ} (hp : ‖p‖<1/2) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (crestAverage (fun q n => (((n:ℝ)/q:ℝ):ℂ)*normalizedPhase P q n))
      atTop (𝓝 (Complex.Gamma (1-I*p))) := by
  have hratio : Tendsto (fun s : ℝ × ℕ => (((s.2:ℝ)/s.1:ℝ):ℂ)) crestCenter (𝓝 1) := by
    simpa only [Function.comp_def,Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp crestCenter_ratio
  have h := hratio.mul (phase_center hp hP)
  rw [one_mul] at h
  apply crest_average_of_concentration (C:=1) (by norm_num) 3 _ h
  filter_upwards [phase_poly hp hP,eventually_ge_atTop (1:ℝ)] with q hh hq
  intro n
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hq0 := zero_le_one.trans hq
  have hratio' : (n:ℝ)/q ≤ (n:ℝ)+q+1 := (div_le_self hn hq).trans (by linarith)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn hq0),one_mul]
  exact (mul_le_mul hratio' (hh n) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end ABCFormal.PoschlSeries
