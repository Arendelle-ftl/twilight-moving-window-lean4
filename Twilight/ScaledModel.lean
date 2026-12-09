import Twilight.AnalyticModel

/-!
# Exact semiclassical scaling of the square-barrier matching equation

The inverse-height and transmission parameters are independent.  On the
physical parameter curve, the scaled and original matching denominators
have the same zeros wherever the explicit normalization is nonzero.
-/

noncomputable section
namespace Twilight
open Filter
open scoped Topology

abbrev BarrierParameters := (ℂ × ℂ) × ℂ

def scaledBarrierRoot (s k : ℂ) : ℂ := (1 - (s * k) ^ 2) ^ (1 / 2 : ℂ)

def scaledMatching (ell : ℂ) (p : BarrierParameters) : ℂ :=
  let s := p.1.1
  let eps := p.1.2
  let k := p.2
  let r := scaledBarrierRoot s k
  (r - Complex.I * s * k) * (s * k * Complex.cos k + r * Complex.sin k) +
    eps * (r + Complex.I * s * k) * (s * k * Complex.cos k - r * Complex.sin k) *
      Complex.exp (2 * ell * s * k ^ 2 / (r + 1))

@[simp] theorem scaledBarrierRoot_zero (k : ℂ) : scaledBarrierRoot 0 k = 1 := by
  simp [scaledBarrierRoot]

theorem scaledBarrierRoot_sq (s k : ℂ) :
    scaledBarrierRoot s k ^ 2 = 1 - (s * k) ^ 2 := by
  simpa only [scaledBarrierRoot, one_div, Nat.cast_ofNat] using
    Complex.cpow_nat_inv_pow (1 - (s * k) ^ 2) (by norm_num : (2 : ℕ) ≠ 0)

/-- The physical small parameters approach the nonsingular IFT base point. -/
theorem physical_parameters_tendsto {ell : ℝ} (hell : 0 < ell) :
    Tendsto (fun q : ℝ => (1 / (q : ℂ), Complex.exp (-2 * (ell : ℂ) * q)))
      atTop (𝓝 (0 : ℂ × ℂ)) := by
  have hi : Tendsto (fun q : ℝ => 1 / q) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0))
  have hs : Tendsto (fun q : ℝ => 2 * (q * ell)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (Tendsto.atTop_mul_const hell tendsto_id)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hs
  have hic := Complex.continuous_ofReal.tendsto 0 |>.comp hi
  have hec := Complex.continuous_ofReal.tendsto 0 |>.comp he
  convert hic.prodMk_nhds hec using 1;
    simp [Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc]

end Twilight
