import ABCFormal.PoschlAxis
import ABCFormal.PoschlSpectral
import ABCFormal.StripFourier

/-! Unwindowed energy Fourier transform for a source projected against the
two outgoing Jost solutions. All pole avoidance is in a finite horizontal
energy strip. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex MeasureTheory
open scoped Topology

def jostPairDensity (g B : ℝ) (A : ℂ → ℂ) (p : ℂ) : ℂ :=
  (rightJost g B (-p) 0*A p - rightJost g B p 0*A (-p))^2 /
    (-4*(Real.pi:ℂ)*p*rightJost g B p 0*rightJost g B (-p) 0)

/-- Principal momentum on the right energy half-plane. -/
theorem root_components {z : ℂ} (_hx : 0 ≤ z.re) :
    Real.sqrt z.re ≤ |(rootEnergy z).re| ∧
    |z.im| = 2*|(rootEnergy z).re| *|(rootEnergy z).im| := by
  have h : rootEnergy z ^ 2 = z := Twilight.energySqrt_sq z
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [pow_two,Complex.mul_re] at hr
  rw [pow_two,Complex.mul_im] at hi
  constructor
  · apply (Real.sqrt_le_left (abs_nonneg _)).mpr
    rw [sq_abs]; nlinarith [sq_nonneg (rootEnergy z).im]
  · rw [← hi, show (rootEnergy z).re * (rootEnergy z).im + (rootEnergy z).im * (rootEnergy z).re =
        2*(rootEnergy z).re*(rootEnergy z).im by ring,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

private theorem wall_high {g : ℝ} (hg : 0≤g) (B : ℝ) :
    ∃ P : ℝ, 1≤P ∧ ∀ p : ℂ, -(1/4:ℝ)≤p.im → P≤|p.re| →
      1/2 ≤ ‖rightJost g B p 0‖ ∧ ‖rightJost g B p 0‖≤2 := by
  obtain ⟨C,hC⟩ := outgoing_profile_tail hg (wallArgument_mem B 0).1.le (wallArgument_mem B 0).2
  refine ⟨1+2*|C|,by linarith [abs_nonneg C],?_⟩
  intro p hpi hpr
  have h := hC p (wallArgument B 0) (by linarith)
    (by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wallArgument_mem B 0).1])
  have h1 : ‖rightJost g B p 0 -1‖ ≤ 1/2 := by
    simp only [rightJost,ofReal_zero,mul_zero,Complex.exp_zero,one_mul]
    by_contra! hf
    nlinarith [le_abs_self C,abs_nonneg C,mul_pos (by linarith [abs_nonneg C] : 0< |p.re|)
      (sub_pos.mpr hf)]
  have ha := norm_sub_norm_le (1:ℂ) (rightJost g B p 0)
  have hb := norm_sub_norm_le (rightJost g B p 0) (1:ℂ)
  rw [norm_sub_rev] at ha
  rw [norm_one] at ha hb
  constructor <;> linarith

theorem pair_density_high {g : ℝ} (hg : 0≤g) (B : ℝ) (A : ℂ → ℂ) {C T : ℝ}
    (_hC : 0≤C) (hA : ∀ p : ℂ, |p.im|≤1/4 → T≤|p.re| → |p.re| *‖A p‖ ≤ C) :
    ∃ R K : ℝ, 1≤R ∧ 0≤K ∧ ∀ z : ℂ, R≤z.re → |z.im|≤1/4 →
      |(rootEnergy z).im|≤1/4 ∧ rightJost g B (rootEnergy z) 0 ≠ 0 ∧
      rightJost g B (-(rootEnergy z)) 0 ≠ 0 ∧
      ‖jostPairDensity g B A (rootEnergy z)‖*(Real.sqrt z.re)^3 ≤ K := by
  obtain ⟨P,hP,hbar⟩ := wall_high hg B
  let Q := max P T
  have hQ : 1≤Q := hP.trans (le_max_left ..)
  refine ⟨Q^2,16*C^2/Real.pi,by nlinarith [sq_nonneg (Q-1)],by positivity,?_⟩
  intro z hR hzi
  let p := rootEnergy z
  have hx : 0≤z.re := (sq_nonneg Q).trans hR
  obtain ⟨hs,hi⟩ := root_components hx
  have hQ' : Q ≤ Real.sqrt z.re := (Real.le_sqrt (by linarith) hx).mpr hR
  have hpr : Q ≤ |p.re| := hQ'.trans hs
  have ht : 1 ≤ |p.re| := hQ.trans hpr
  have hpm : |p.im|≤1/4 := by
    change |z.im| = 2*|p.re| *|p.im| at hi
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (abs_nonneg p.im)]
  have hp0 := (le_max_left P T).trans hpr
  have hpT := (le_max_right P T).trans hpr
  have hminus : |(-p).re|=|p.re| := by simp
  have hIm : |(-p).im|≤1/4 := by simpa using hpm
  obtain ⟨hF,hF'⟩ := hbar p (abs_le.mp hpm).1 hp0
  obtain ⟨hG,hG'⟩ := hbar (-p) (abs_le.mp hIm).1 (hminus ▸ hp0)
  refine ⟨hpm,norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hF),
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hG),?_⟩
  change ‖jostPairDensity g B A p‖*(Real.sqrt z.re)^3 ≤ 16*C^2/Real.pi
  let N := rightJost g B (-p) 0*A p-rightJost g B p 0*A (-p)
  have hAp := hA p hpm hpT
  have hAm := hA (-p) hIm (hminus ▸ hpT)
  rw [hminus] at hAm
  have hnum : |p.re| *‖N‖≤4*C := by
    have hh := norm_sub_le (rightJost g B (-p) 0*A p) (rightJost g B p 0*A (-p))
    rw [norm_mul,norm_mul] at hh
    have h : ‖N‖≤2*‖A p‖+2*‖A (-p)‖ := hh.trans (add_le_add
      (mul_le_mul_of_nonneg_right hG' (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hF' (norm_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg p.re)]
  have hnorm : ‖jostPairDensity g B A p‖ =
      ‖N‖^2 / (4*Real.pi*‖p‖*‖rightJost g B p 0‖*‖rightJost g B (-p) 0‖) := by
    simp [jostPairDensity,N,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have hpn : |p.re|≤‖p‖ := Complex.abs_re_le_norm p
  have hp0' : 0 < |p.re| := by linarith
  have hden : Real.pi*|p.re| ≤ 4*Real.pi*‖p‖*‖rightJost g B p 0‖*‖rightJost g B (-p) 0‖ := by
    calc
      _ = 4*Real.pi*|p.re| *(1/2)*(1/2) := by ring
      _ ≤ _ := by gcongr
  have hsq : (|p.re| *‖N‖)^2 ≤ (4*C)^2 := by gcongr
  rw [hnorm]
  calc
    _ ≤ (‖N‖^2 / (Real.pi*|p.re|))*|p.re|^3 := by
      apply mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 3) (by positivity) (by positivity)
    _ = (|p.re| *‖N‖)^2/Real.pi := by field_simp [hp0'.ne',Real.pi_ne_zero]
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ Real.pi_pos.le; nlinarith

end ABCFormal.PoschlSeries
