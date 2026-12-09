import ABCFormal.ProfilePoleCapExpectation
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-! The Dirichlet form domain in the graph realization (function, weak
derivative). Both components have the half-line L² topology. A bounded
potential gives a continuous quadratic form on this realization. -/
noncomputable section
namespace ABCFormal.PaperCriteriaForm
open MeasureTheory Set Filter ProfilePoleCap ProfileModel
open scoped Topology ENNReal RealInnerProductSpace

abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
abbrev H := Lp ℝ 2 μ

/-- Interior compactly supported C¹ tests, embedded together with their
derivative. Taking their closure in the product gives the zero-trace form
domain. Representatives at individual points play no role. -/
def formCore : Set (H × H) := {z | ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
    HasCompactSupport f ∧ tsupport f ⊆ Ioi 0 ∧
    (z.1 : ℝ → ℝ) =ᵐ[μ] f ∧ (z.2 : ℝ → ℝ) =ᵐ[μ] deriv f}

def dirichletFormDomain : Set (H × H) := closure formCore

private def multiplication {V : ℝ → ℝ} (hV : MemLp V ∞ μ) : H →L[ℝ] H :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (hV.toLp V)

private theorem multiplication_ae {V : ℝ → ℝ} (hV : MemLp V ∞ μ) (f : H) :
    (multiplication hV f : ℝ → ℝ) =ᵐ[μ] fun x => V x * f x := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hV.toLp V) f
  filter_upwards [h, hV.coeFn_toLp] with x he hv
  exact he.trans (by simp [hv])

theorem mass_eq (f : H) :
    ‖f‖^2 = ∫ x in Ioi (0:ℝ), (f x)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [pow_two])

private theorem potential_eq {V : ℝ → ℝ} (hV : MemLp V ∞ μ) (f : H) :
    ⟪f, multiplication hV f⟫ = ∫ x in Ioi (0:ℝ), V x * (f x)^2 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplication_ae hV f] with x hx
  rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

/-- Rayleigh's inequality on every pair in the actual graph-norm closure,
with the ordinary integrals of the represented function and derivative. -/
theorem cap_rayleigh_form_domain {V u du : ℝ → ℝ} {E : ℝ} (s : CapState V E u du)
    (hV : MemLp V ∞ μ) {z : H × H} (hz : z ∈ dirichletFormDomain) :
    E * (∫ x in Ioi (0:ℝ), (z.1 x)^2) ≤
      (∫ x in Ioi (0:ℝ), (z.2 x)^2) + ∫ x in Ioi (0:ℝ), V x * (z.1 x)^2 := by
  let C : Set (H × H) := {w | E * ‖w.1‖^2 ≤ ‖w.2‖^2 + ⟪w.1, multiplication hV w.1⟫}
  have hC : IsClosed C := isClosed_le (continuous_const.mul (continuous_fst.norm.pow 2))
    ((continuous_snd.norm.pow 2).add
      (continuous_fst.inner ((multiplication hV).continuous.comp continuous_fst)))
  have hin : formCore ⊆ C := by
    rintro w ⟨f, hc, hcompact, hs, hw, hd⟩
    have hiv := L2.integrable_inner (𝕜 := ℝ) w.1 (multiplication hV w.1)
    have hid := L2.integrable_inner (𝕜 := ℝ) w.2 w.2
    have hv : IntegrableOn (fun x => V x*(f x)^2) (Ioi 0) := by
      apply hiv.congr
      filter_upwards [multiplication_ae hV w.1, hw] with x he hf
      rw [he, hf, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      ring
    have hd' : IntegrableOn (fun x => deriv f x ^ 2) (Ioi 0) := by
      apply hid.congr
      filter_upwards [hd] with x hx
      rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      ring
    have hcore := s.variational f hc hcompact hs
    rw [integral_add hd' hv] at hcore
    change E * ‖w.1‖^2 ≤ ‖w.2‖^2 + ⟪w.1, multiplication hV w.1⟫
    rw [mass_eq, mass_eq, potential_eq]
    have hf1 : (∫ x, (w.1 x)^2 ∂μ) = ∫ x, (f x)^2 ∂μ :=
      integral_congr_ae (hw.mono (fun x hx => congrArg (·^2) hx))
    have hf2 : (∫ x, (w.2 x)^2 ∂μ) = ∫ x, (deriv f x)^2 ∂μ :=
      integral_congr_ae (hd.mono (fun x hx => congrArg (·^2) hx))
    have hf3 : (∫ x, V x * (w.1 x)^2 ∂μ) = ∫ x, V x * (f x)^2 ∂μ :=
      integral_congr_ae (hw.mono (fun x hx => congrArg (fun r => V x*r^2) hx))
    change E * (∫ x, (w.1 x)^2 ∂μ) ≤ (∫ x, (w.2 x)^2 ∂μ) + ∫ x, V x * (w.1 x)^2 ∂μ
    rw [hf1, hf2, hf3]
    exact hcore
  have hout := closure_minimal hin hC hz
  change E * ‖z.1‖^2 ≤ ‖z.2‖^2 + ⟪z.1, multiplication hV z.1⟫ at hout
  simpa only [mass_eq, potential_eq] using hout

/-- The complex form is the sum of the forms on its real and imaginary
parts, realized in the two copies of the real Dirichlet graph. -/
theorem cap_rayleigh_complex_form_domain {V u du : ℝ → ℝ} {E : ℝ}
    (s : CapState V E u du) (hV : MemLp V ∞ μ) {a b : H × H}
    (ha : a ∈ dirichletFormDomain) (hb : b ∈ dirichletFormDomain) :
    E * ((∫ x, (a.1 x)^2 ∂μ) + ∫ x, (b.1 x)^2 ∂μ) ≤
      ((∫ x, (a.2 x)^2 ∂μ) + ∫ x, (b.2 x)^2 ∂μ) +
      ((∫ x, V x * (a.1 x)^2 ∂μ) + ∫ x, V x * (b.1 x)^2 ∂μ) := by
  have a' := cap_rayleigh_form_domain s hV ha
  have b' := cap_rayleigh_form_domain s hV hb
  dsimp only [μ] at *
  linarith

/-- The finite-profile cap is an essentially bounded potential at every
fixed height. No L-infinity assumption is needed from the application. -/
theorem cap_potential_bounded (B : Barrier) (vc q : ℝ) :
    MemLp (BarrierWave.potential B vc q) ∞ μ := by
  have hF : ProfileTransfer.FiniteProfile (BarrierWave.potential B vc q) :=
    .glue (B.a+B.d) (patch_profile (.smooth continuous_const)
      ((shifted_profile B.finite B.a).scale (q^2)) B.a) continuous_const
  obtain ⟨M,hM⟩ := B.bounded
  apply memLp_top_of_bound hF.measurable.aestronglyMeasurable (q^2 * max |M| |vc|)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  unfold BarrierWave.potential continueAt ProfileWall.potential
  split_ifs with hx ha
  · rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg q)
  · have hxd : x-B.a ∈ Icc 0 B.d := by constructor <;> linarith
    rw [abs_mul, abs_of_nonneg (sq_nonneg q), abs_of_nonneg (B.nonneg _ hxd)]
    exact mul_le_mul_of_nonneg_left ((hM _ hxd).trans ((le_abs_self M).trans (le_max_left ..))) (sq_nonneg q)
  · simp only [abs_zero]
    exact mul_nonneg (sq_nonneg q) ((abs_nonneg M).trans (le_max_left ..))

end ABCFormal.PaperCriteriaForm
