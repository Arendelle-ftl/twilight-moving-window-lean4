import Twilight.AnalyticModel
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Entire transfer functions in the energy variable

An even entire function composed with a square root is entire.  Away from
zero we use a local analytic square root normalized at the point in question;
at zero we use continuity and Riemann's removable-singularity theorem.  Thus
the apparent branch cut in the barrier momentum disappears from the transfer
functions themselves, including at the barrier top.
-/

noncomputable section
namespace Twilight
open Filter
open scoped Topology

def energySqrt (w : ℂ) : ℂ := w ^ (1 / 2 : ℂ)

theorem energySqrt_sq (w : ℂ) : energySqrt w ^ 2 = w := by
  simpa only [energySqrt, one_div, Nat.cast_ofNat] using
    Complex.cpow_nat_inv_pow w (by norm_num : (2 : ℕ) ≠ 0)

@[simp] theorem energySqrt_zero : energySqrt 0 = 0 := by simp [energySqrt]

/-- An even function takes the same value at any two square roots. -/
theorem even_eq_of_sq_eq {f : ℂ → ℂ} (heven : ∀ z, f (-z) = f z)
    {a b : ℂ} (hsq : a ^ 2 = b ^ 2) : f a = f b := by
  have hm : (a - b) * (a + b) = 0 := by
    calc
      _ = a ^ 2 - b ^ 2 := by ring
      _ = 0 := by rw [hsq]; ring
  rcases mul_eq_zero.mp hm with hm | hm
  · rw [sub_eq_zero.mp hm]
  · have hab : a = -b := eq_neg_iff_add_eq_zero.mpr hm
    rw [hab, heven]

/-- The square-root branch can be changed locally without affecting an even
function. No branch-cut restriction is imposed on the point `w`. -/
theorem analyticAt_even_energySqrt_of_ne_zero {f : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (heven : ∀ z, f (-z) = f z)
    {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (fun z => f (energySqrt z)) w := by
  let g : ℂ → ℂ := fun z => energySqrt w * energySqrt (z / w)
  have hslit : w / w ∈ Complex.slitPlane := by
    rw [div_self hw]
    exact Complex.one_mem_slitPlane
  have hg : AnalyticAt ℂ g w := by
    exact analyticAt_const.mul
      ((analyticAt_id.div analyticAt_const hw).cpow analyticAt_const hslit)
  have hgsq : ∀ z, g z ^ 2 = z := by
    intro z
    dsimp [g]
    rw [mul_pow, energySqrt_sq, energySqrt_sq]
    field_simp
  have hfun : (fun z => f (energySqrt z)) = (fun z => f (g z)) := by
    funext z
    apply even_eq_of_sq_eq heven
    rw [energySqrt_sq, hgsq]
  rw [hfun]
  exact (hf (g w)).comp hg

/-- Continuity of the chosen square root is needed only at zero. -/
theorem continuousAt_energySqrt_zero : ContinuousAt energySqrt 0 := by
  exact Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl (by norm_num : (0 : ℝ) ≤ (0 : ℂ).re)) (by norm_num)

/-- An entire even function descends through the squaring map to an entire
function of energy, including both the negative axis and the origin. -/
theorem analyticAt_even_energySqrt {f : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (heven : ∀ z, f (-z) = f z) (w : ℂ) :
    AnalyticAt ℂ (fun z => f (energySqrt z)) w := by
  by_cases hw : w = 0
  · subst w
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (analyticAt_even_energySqrt_of_ne_zero hf heven hz).differentiableAt
    · exact (hf (energySqrt 0)).continuousAt.comp continuousAt_energySqrt_zero
  · exact analyticAt_even_energySqrt_of_ne_zero hf heven hw

def energyBarrierCosine (ell w : ℂ) : ℂ :=
  Complex.cosh (energySqrt w * ell)

def energyBarrierSine (ell w : ℂ) : ℂ :=
  sinhOverK (energySqrt w) ell

theorem analyticAt_energyBarrierCosine (ell w : ℂ) :
    AnalyticAt ℂ (energyBarrierCosine ell) w := by
  apply analyticAt_even_energySqrt (f := fun K => Complex.cosh (K * ell))
  · intro z
    exact (Complex.differentiable_cosh.analyticAt _).comp
      (analyticAt_id.mul analyticAt_const)
  · intro z
    simp only [neg_mul, Complex.cosh_neg]

theorem analyticAt_energyBarrierSine (ell w : ℂ) :
    AnalyticAt ℂ (energyBarrierSine ell) w :=
  analyticAt_even_energySqrt (fun K => analyticAt_sinhOverK K ell)
    (fun K => sinhOverK_neg K ell) w

theorem energyBarrierCosine_eq (ell : ℂ) {K w : ℂ} (hK : K ^ 2 = w) :
    energyBarrierCosine ell w = Complex.cosh (K * ell) := by
  apply even_eq_of_sq_eq (f := fun z => Complex.cosh (z * ell))
    (fun z => by simp only [neg_mul, Complex.cosh_neg])
  rw [energySqrt_sq, hK]

theorem energyBarrierSine_eq (ell : ℂ) {K w : ℂ} (hK : K ^ 2 = w) :
    energyBarrierSine ell w = sinhOverK K ell := by
  apply even_eq_of_sq_eq (f := fun z => sinhOverK z ell) (fun z => sinhOverK_neg z ell)
  rw [energySqrt_sq, hK]

@[simp] theorem energyBarrierSine_zero (ell : ℂ) : energyBarrierSine ell 0 = ell := by
  simp [energyBarrierSine]

/-- The determinant-one identity holds throughout the complex energy plane,
including the removable barrier-top point. -/
theorem energyBarrier_determinant (ell w : ℂ) :
    energyBarrierCosine ell w ^ 2 - w * energyBarrierSine ell w ^ 2 = 1 := by
  have h := transfer_determinant_complex (energySqrt w) ell
  rwa [energySqrt_sq] at h

end Twilight
