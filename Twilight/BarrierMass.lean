import Twilight.ResonanceLocation
import Twilight.UniformThresholdAnalytic
import Twilight.MiddleStrip

/-!
# The barrier contribution is negligible in the normalized outgoing mass

A coarse bound for the actual Jost solution suffices. The estimate for
`sinhOverK` is regular even at K=0; no division by the barrier momentum and
no resonance-zero assumption occur in this proof.
-/

noncomputable section
namespace Twilight
open MeasureTheory Filter Set
open scoped Topology

/-- A uniform spatial bound for the outgoing solution in the barrier. -/
theorem barrierJost_norm_bound {q ell M x : ℝ} {k : ℂ}
    (hq : 1 ≤ q) (hell : 0 ≤ ell) (hM : 0 ≤ M)
    (hk : ‖k‖ ≤ M) (hMq : M ^ 2 ≤ q) (hx : x ∈ Icc 1 (1 + ell)) :
    ‖barrierJost k (rightBarrierRoot q k) (ell : ℂ) (x : ℂ)‖ ≤
      ((1 + M * ell) * Real.exp ell) * Real.exp (q * ell) := by
  let K := rightBarrierRoot q k
  let d := 1 + ell - x
  let H := Real.exp ((q + 1) * ell)
  have hqp : 0 < q := by linarith
  have hd : 0 ≤ d := by dsimp [d]; linarith [hx.2]
  have hdell : d ≤ ell := by dsimp [d]; linarith [hx.1]
  have hk2 : ‖k‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg k]
  have hgap : ‖K - (q : ℂ)‖ ≤ 1 :=
    (rightBarrierRoot_gap hqp k).trans ((div_le_one hqp).mpr (hk2.trans hMq))
  have hKre : 0 ≤ K.re := rightBarrierRoot_re_nonneg q k
  have hKreup : K.re ≤ q + 1 := by
    have h := Complex.re_le_norm (K - (q : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    linarith
  have hexp : Real.exp |(K * (d : ℂ)).re| ≤ H := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [abs_of_nonneg (mul_nonneg hKre hd)]
    exact Real.exp_le_exp.mpr (mul_le_mul hKreup hdell hd (by linarith))
  have hc : ‖Complex.cosh (K * (d : ℂ))‖ ≤ H :=
    (norm_cosh_le_exp_abs_re _).trans hexp
  have hs : ‖sinhOverK K (d : ℂ)‖ ≤ ell * H := by
    have h := norm_sinhOverK_le K (d : ℂ)
    rw [Complex.norm_of_nonneg hd] at h
    exact h.trans (mul_le_mul hdell hexp (Real.exp_pos _).le hell)
  have harg : 1 + (ell : ℂ) - (x : ℂ) = (d : ℂ) := by
    dsimp [d]
    push_cast
    rfl
  have hb : ‖barrierJost k K (ell : ℂ) (x : ℂ)‖ ≤ (1 + M * ell) * H := by
    rw [barrierJost, harg]
    calc
      _ ≤ ‖Complex.cosh (K * (d : ℂ))‖ + ‖Complex.I * k * sinhOverK K (d : ℂ)‖ := norm_sub_le _ _
      _ = ‖Complex.cosh (K * (d : ℂ))‖ + ‖k‖ * ‖sinhOverK K (d : ℂ)‖ := by
        simp only [norm_mul, Complex.norm_I, one_mul]
      _ ≤ H + M * (ell * H) := add_le_add hc (mul_le_mul hk hs (norm_nonneg _) hM)
      _ = (1 + M * ell) * H := by ring
  have hH : H = Real.exp ell * Real.exp (q * ell) := by
    dsimp [H]
    rw [show (q + 1) * ell = ell + q * ell by ring, Real.exp_add]
  simpa only [hH, mul_assoc] using hb

/-- A model-specific upper bound for the actual barrier L² mass. -/
theorem outgoingBarrierMass_bound {q ell M : ℝ} {k : ℂ}
    (hq : 1 ≤ q) (hell : 0 ≤ ell) (hM : 0 ≤ M)
    (hk : ‖k‖ ≤ M) (hMq : M ^ 2 ≤ q) :
    outgoingBarrierMass k (rightBarrierRoot q k) ell ≤
      ell * (((1 + M * ell) * Real.exp ell) ^ 2 * (Real.exp (q * ell)) ^ 2) := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 1) (b := 1 + ell)
    (f := fun x : ℝ => Complex.normSq
      (barrierJost k (rightBarrierRoot q k) (ell : ℂ) (x : ℂ)))
    (C := (((1 + M * ell) * Real.exp ell) * Real.exp (q * ell)) ^ 2)
    (fun x hx => by
      have hx' : x ∈ Icc (1 : ℝ) (1 + ell) := by
        rw [Set.uIoc_of_le (by linarith : (1 : ℝ) ≤ 1 + ell)] at hx
        exact ⟨hx.1.le, hx.2⟩
      have hb := barrierJost_norm_bound hq hell hM hk hMq hx'
      rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (barrierJost k (rightBarrierRoot q k) (ell : ℂ) (x : ℂ))])
  rw [show 1 + ell - (1 : ℝ) = ell by ring, abs_of_nonneg hell] at hi
  have hmass : outgoingBarrierMass k (rightBarrierRoot q k) ell ≤
      ‖outgoingBarrierMass k (rightBarrierRoot q k) ell‖ := by
    simpa only [Real.norm_eq_abs] using le_abs_self (outgoingBarrierMass k (rightBarrierRoot q k) ell)
  apply hmass.trans
  unfold outgoingBarrierMass
  exact hi.trans_eq (by ring)

/-- Any branch with a finite complex limit has negligible barrier mass after the physical
q⁻² exp(-2q ell) normalization. This requires no equation for the branch. -/
theorem tendsto_normalized_outgoingBarrierMass {ell : ℝ} (hell : 0 < ell)
    {a : ℂ} {k : ℝ → ℂ} (hk : Tendsto k atTop (𝓝 a)) :
    Tendsto (fun q : ℝ => (q⁻¹) ^ 2 * Real.exp (-2 * q * ell) *
      outgoingBarrierMass (k q) (rightBarrierRoot q (k q)) ell) atTop (𝓝 0) := by
  let M := ‖a‖ + 1
  let C := ell * ((1 + M * ell) * Real.exp ell) ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hkbound : ∀ᶠ q : ℝ in atTop, ‖k q‖ ≤ M := by
    have hlt : ‖a‖ < M := by dsimp [M]; linarith
    exact (hk.norm.eventually (Iio_mem_nhds hlt)).mono fun _ h => h.le
  have hlim : Tendsto (fun q : ℝ => C * (q⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      ((tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0)).pow 2).const_mul C
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [] with q
    apply mul_nonneg
    · positivity
    · exact intervalIntegral.integral_nonneg (by linarith)
        (fun _ _ => Complex.normSq_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (M ^ 2), hkbound]
      with q hq hMq hkq
    have hb := outgoingBarrierMass_bound hq hell.le hM hkq hMq
    have he : Real.exp (-2 * q * ell) * (Real.exp (q * ell)) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      convert Real.exp_zero using 1; ring_nf
    have hscale : 0 ≤ (q⁻¹) ^ 2 * Real.exp (-2 * q * ell) := by positivity
    calc
      _ ≤ (q⁻¹) ^ 2 * Real.exp (-2 * q * ell) *
        (ell * (((1 + M * ell) * Real.exp ell) ^ 2 * (Real.exp (q * ell)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hb hscale
      _ = C * (q⁻¹) ^ 2 := by
        calc
          _ = C * (q⁻¹) ^ 2 *
              (Real.exp (-2 * q * ell) * (Real.exp (q * ell)) ^ 2) := by dsimp [C]; ring
          _ = _ := by rw [he, mul_one]

end Twilight
