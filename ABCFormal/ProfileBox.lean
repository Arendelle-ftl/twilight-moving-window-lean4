import ABCFormal.CapWave
import Twilight.AnalyticModel

/-! Inside the free well, the wall-normalized solution, its actual spatial
norm and its overlap with the normalized first Dirichlet mode. All
integrals use the physical coordinate on the interval [0,a]. -/
noncomputable section
namespace ABCFormal.ProfileBox
open Set Filter Complex MeasureTheory
open scoped Topology Interval
def freq (a : ℝ) := Real.pi / a
def box (a x : ℝ) := Real.sqrt (2/a) * Real.sin (freq a * x)
def mode (p : ℂ) (x : ℝ) := (x:ℂ) * Twilight.sineQuotient (p*x)
def overlap (a : ℝ) (p : ℂ) := ∫ x : ℝ in (0:ℝ)..a, mode p x * (box a x:ℂ)
def size (a : ℝ) (p : ℂ) := Real.sqrt (∫ x : ℝ in (0:ℝ)..a, ‖mode p x‖^2)
def scale (a : ℝ) := freq a * Real.sqrt (2/a)

theorem mode_zero (x : ℝ) : mode 0 x = x := by simp [mode]
theorem mode_eq {p : ℂ} (hp : p ≠ 0) (x : ℝ) : mode p x = Complex.sin (p*x)/p := by
  by_cases hx : x=0
  · simp [hx,mode]
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  simp only [mode,Twilight.sineQuotient,ite_eq_right (mul_ne_zero hp hx')]
  field_simp
theorem mode_joint : Continuous (fun t : ℂ × ℝ => mode t.1 t.2) :=
  (Complex.continuous_ofReal.comp continuous_snd).mul
    (Twilight.differentiable_sineQuotient.continuous.comp
      (continuous_fst.mul (Complex.continuous_ofReal.comp continuous_snd)))
theorem continuous_box (a : ℝ) : Continuous (box a) := by unfold box; fun_prop
theorem continuous_overlap (a : ℝ) : Continuous (overlap a) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact mode_joint.mul ((Complex.continuous_ofReal.comp (continuous_box a)).comp continuous_snd)
theorem continuous_size (a : ℝ) : Continuous (size a) :=
  Real.continuous_sqrt.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (mode_joint.norm.pow 2) 0 a)
theorem freq_pos {a : ℝ} (ha : 0<a) : 0<freq a := div_pos Real.pi_pos ha
theorem scale_pos {a : ℝ} (ha : 0<a) : 0<scale a :=
  mul_pos (freq_pos ha) (Real.sqrt_pos.mpr (by positivity))
theorem freq_mul {a : ℝ} (ha : 0<a) : freq a * a = Real.pi := div_mul_cancel₀ _ ha.ne'
theorem box_normalized {a : ℝ} (ha : 0<a) :
    (∫ x : ℝ in (0:ℝ)..a, box a x ^ 2) = 1 := by
  have hs : (∫ x : ℝ in (0:ℝ)..a, Real.sin (freq a*x)^2) = a/2 := by
    change (∫ x : ℝ in (0:ℝ)..a, (fun y : ℝ => Real.sin y^2) (freq a*x)) = _
    rw [intervalIntegral.integral_comp_mul_left (fun y : ℝ => Real.sin y^2) (freq_pos ha).ne',mul_zero,
      freq_mul ha,integral_sin_sq]
    simp only [Real.sin_zero,Real.sin_pi,zero_mul,sub_self,zero_add,sub_zero,smul_eq_mul]
    dsimp [freq]
    field_simp [ha.ne',Real.pi_ne_zero]
  simp only [box,mul_pow,intervalIntegral.integral_const_mul,hs,
    Real.sq_sqrt (show 0≤2/a by positivity)]
  field_simp [ha.ne']
theorem mode_at_frequency {a : ℝ} (ha : 0<a) (x : ℝ) :
    mode (freq a:ℂ) x = ((box a x / scale a : ℝ):ℂ) := by
  have hk := (freq_pos ha).ne'
  have hs := (Real.sqrt_pos.mpr (by positivity : 0<2/a)).ne'
  rw [mode_eq (Complex.ofReal_ne_zero.mpr hk),← Complex.ofReal_mul,← Complex.ofReal_sin,
    ← Complex.ofReal_div]
  congr 1
  dsimp [box,scale]
  field_simp
theorem overlap_at_frequency {a : ℝ} (ha : 0<a) :
    overlap a (freq a) = ((1/scale a:ℝ):ℂ) := by
  have h (x : ℝ) : mode (freq a:ℂ) x * (box a x:ℂ) = (((1/scale a)*box a x^2:ℝ):ℂ) := by
    rw [mode_at_frequency ha,← Complex.ofReal_mul]
    congr 1
    ring
  simp only [overlap,h,intervalIntegral.integral_ofReal,intervalIntegral.integral_const_mul,
    box_normalized ha,mul_one]
theorem size_at_frequency {a : ℝ} (ha : 0<a) : size a (freq a) = 1/scale a := by
  have h (x : ℝ) : ‖mode (freq a:ℂ) x‖^2 = (1/scale a)^2 * box a x^2 := by
    rw [mode_at_frequency ha,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  simp only [size,h,intervalIntegral.integral_const_mul,box_normalized ha,mul_one,
    Real.sqrt_sq (one_div_nonneg.mpr (scale_pos ha).le)]
theorem overlap_zero_pos {a : ℝ} (ha : 0<a) : 0 < (overlap a 0).re := by
  have h : overlap a 0 = ((∫ x : ℝ in (0:ℝ)..a, x*box a x : ℝ):ℂ) := by
    simp [overlap,mode_zero,Complex.ofReal_mul,← intervalIntegral.integral_ofReal]
  rw [h,Complex.ofReal_re]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_id.mul
    (continuous_box a)).intervalIntegrable ..) _ ha
  intro x hx
  apply mul_pos hx.1
  apply mul_pos (Real.sqrt_pos.mpr (by positivity))
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos (freq_pos ha) hx.1)
  rw [← freq_mul ha]
  exact mul_lt_mul_of_pos_left hx.2 (freq_pos ha)

theorem size_zero_pos {a : ℝ} (ha : 0<a) : 0<size a 0 := by
  unfold size
  apply Real.sqrt_pos.mpr
  simp only [mode_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_id.pow 2).intervalIntegrable ..) (fun x hx => sq_pos_of_pos hx.1) ha

/-- Energy residue as a limit in the local momentum coordinate. -/
theorem energy_residue {p : ℂ} {F N : ℂ → ℂ}
    (hF : DifferentiableAt ℂ F p) (hz : F p=0) (hd : deriv F p≠0)
    (hN : ContinuousAt N p) :
    Tendsto (fun k : ℂ => (p^2-k^2)*(N k/F k)) (𝓝[≠] p)
      (𝓝 (-(2*p)*N p / deriv F p)) := by
  have hden := hasDerivAt_iff_tendsto_slope.mp hF.hasDerivAt
  have hnum := ((((continuousAt_const (y:=p)).add (continuousAt_id (x:=p))).neg.mul hN).continuousWithinAt (s:={p}ᶜ)).tendsto
  have H := hnum.div hden hd
  simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, id_eq, ← two_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hkp : k-p ≠ 0 := sub_ne_zero.mpr hk
  simp only [slope_def_field, hz, sub_zero, Pi.div_apply, Pi.neg_apply, Pi.add_apply, Pi.mul_apply, id_eq]
  by_cases hz' : F k = 0
  · simp [hz']
  field_simp; ring

end ABCFormal.ProfileBox
