import ABCFormal.OperatorResolvent
import ABCFormal.MovingUnitaryUndamping
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Spectral representation from boundary values (Lemma 1.3)

For an arbitrary closed self-adjoint operator `A` on an arbitrary complex
Hilbert space, and any strongly continuous unitary group `U` whose derivative
on the domain of `A` is `-i A`, the matrix element `⟨g, U t f⟩` is the Fourier
integral of the boundary value of the resolvent jump. The boundary value is
taken along an arbitrary sequence of positive heights tending to zero. By
Stone's theorem such a group exists and is unique; the half-line Dirichlet
groups of the applications are instances.
-/

set_option maxHeartbeats 1000000
noncomputable section
namespace ABCFormal.AbstractStone
open MeasureTheory Set Filter OperatorResolvent
open scoped Topology FourierTransform

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- A strongly continuous unitary group whose derivative on the domain of the
self-adjoint operator `A` is `-i A`. -/
structure Generated (A : Realization X) where
  U : ℝ → X →L[ℂ] X
  norm_eq (t : ℝ) (u : X) : ‖U t u‖ = ‖u‖
  cont (u : X) : Continuous fun t => U t u
  zero : U 0 = 1
  deriv (t : ℝ) (v : A.op.domain) :
    HasDerivAt (fun s => U s (v : X)) (U t ((-Complex.I) • A.op v)) t

variable {A : Realization X} (G : Generated A)

theorem damped_norm (z : ℂ) (u : X) (t : ℝ) :
    ‖Complex.exp (Complex.I * z * (t : ℂ)) • G.U t u‖ = Real.exp (-z.im * t) * ‖u‖ := by
  rw [norm_smul, G.norm_eq, Complex.norm_exp]
  congr 2
  simp

theorem damped_continuous (z : ℂ) (u : X) :
    Continuous (fun t : ℝ => Complex.exp (Complex.I * z * (t : ℂ)) • G.U t u) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul (G.cont u)

theorem damped_integrable (z : ℂ) (hz : 0 < z.im) (u : X) :
    IntegrableOn (fun t : ℝ => Complex.exp (Complex.I * z * (t : ℂ)) • G.U t u) (Ioi 0) := by
  have hi := (integrableOn_exp_mul_Ioi (a := -z.im) (by linarith) 0).mul_const ‖u‖
  apply hi.mono' (damped_continuous G z u).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => (damped_norm G z u t).le

theorem damped_integrable_negative (z : ℂ) (hz : z.im < 0) (u : X) :
    IntegrableOn (fun t : ℝ => Complex.exp (Complex.I * z * (t : ℂ)) • G.U t u) (Iic 0) := by
  have hi := (integrableOn_exp_mul_Iic (a := -z.im) (by linarith) 0).mul_const ‖u‖
  apply hi.mono' (damped_continuous G z u).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => (damped_norm G z u t).le

theorem damped_tendsto_zero (z : ℂ) (hz : 0 < z.im) (u : X) :
    Tendsto (fun t : ℝ => Complex.exp (Complex.I * z * (t : ℂ)) • G.U t u) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [damped_norm]
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (by linarith : -z.im < 0) tendsto_id)
  simpa using he.mul_const ‖u‖

theorem damped_tendsto_zero_negative (z : ℂ) (hz : z.im < 0) (u : X) :
    Tendsto (fun t : ℝ => Complex.exp (Complex.I * z * (t : ℂ)) • G.U t u) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [damped_norm]
  have he := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_pos (by linarith : 0 < -z.im)).mpr tendsto_id)
  simpa using he.mul_const ‖u‖

/-- Differentiating the damped orbit of a resolvent value removes the operator
and leaves the original vector. -/
theorem damped_resolvent_hasDerivAt (z : ℂ) (hz : z.im ≠ 0) (f : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * z * (s : ℂ)) •
      G.U s (halfLineResolvent A z hz f))
      ((-Complex.I) • (Complex.exp (Complex.I * z * (t : ℂ)) • G.U t f)) t := by
  let v := halfLineResolventDomain A z hz f
  have he : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * z * (s : ℂ)))
      (Complex.exp (Complex.I * z * (t : ℂ)) * (Complex.I * z)) t := by
    simpa using (((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * z)).cexp).comp_ofReal
  have h := he.smul (G.deriv t v)
  have hH : A.op v = f + z • (v : X) := sub_eq_iff_eq_add.mp (halfLineResolvent_equation A z hz f)
  rw [hH] at h
  simp only [smul_add, map_add, map_smul] at h
  have h' := h.congr_deriv (show _ = (-Complex.I) •
    (Complex.exp (Complex.I * z * (t : ℂ)) • G.U t f) by module)
  simpa only [Pi.smul_def, halfLineResolvent_apply, v] using! h'

/-- The upper Laplace transform of the group is `-i` times the resolvent. -/
theorem laplace_eq_resolvent (z : ℂ) (hz : 0 < z.im) (f : X) :
    (∫ t : ℝ in Ioi 0, Complex.exp (Complex.I * z * (t : ℂ)) • G.U t f) =
      (-Complex.I) • halfLineResolvent A z (ne_of_gt hz) f := by
  have hi := (damped_integrable G z hz f).smul (-Complex.I)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (_ : t ∈ Ici (0 : ℝ)) => damped_resolvent_hasDerivAt G z (ne_of_gt hz) f t)
    hi (damped_tendsto_zero G z hz (halfLineResolvent A z (ne_of_gt hz) f))
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, G.zero,
    one_apply_eq_self, zero_sub, integral_smul] at h
  have hh := congrArg (fun v : X => Complex.I • v) h
  simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, smul_neg, neg_smul] using hh

/-- The lower Laplace transform of the group is `i` times the resolvent. -/
theorem laplace_eq_resolvent_negative (z : ℂ) (hz : z.im < 0) (f : X) :
    (∫ t : ℝ in Iic 0, Complex.exp (Complex.I * z * (t : ℂ)) • G.U t f) =
      Complex.I • halfLineResolvent A z (ne_of_lt hz) f := by
  have hi := (damped_integrable_negative G z hz f).smul (-Complex.I)
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun t (_ : t ∈ Iic (0 : ℝ)) => damped_resolvent_hasDerivAt G z (ne_of_lt hz) f t)
    hi (damped_tendsto_zero_negative G z hz (halfLineResolvent A z (ne_of_lt hz) f))
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, G.zero,
    one_apply_eq_self, sub_zero, integral_smul] at h
  have hh := congrArg (fun v : X => Complex.I • v) h
  simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using hh

/-- The resolvent, extended by zero to the real axis. -/
def totalResolvent (A : Realization X) (z : ℂ) : X →L[ℂ] X :=
  if hz : z.im ≠ 0 then halfLineResolvent A z hz else 0

theorem totalResolvent_of_nonreal (A : Realization X) (z : ℂ) (hz : z.im ≠ 0) :
    totalResolvent A z = halfLineResolvent A z hz := by
  simp only [totalResolvent, dite_eq_left hz]

/-- The resolvent jump `R(E+iη) - R(E-iη)` at height `η`. -/
def resolventJump (A : Realization X) (E η : ℝ) : X →L[ℂ] X :=
  totalResolvent A ((E : ℂ) + (η : ℂ) * Complex.I) - totalResolvent A ((E : ℂ) - (η : ℂ) * Complex.I)

def scalarJump (A : Realization X) (f g : X) (E η : ℝ) : ℂ :=
  @inner ℂ _ _ g (resolventJump A E η f)

/-- The exponentially damped matrix element of the group. -/
def dampedMatrixElement (η : ℝ) (f g : X) (t : ℝ) : ℂ :=
  Complex.exp (-(η : ℂ) * ((|t| : ℝ) : ℂ)) * @inner ℂ X _ g (G.U t f)

theorem continuous_dampedMatrixElement (η : ℝ) (f g : X) :
    Continuous (dampedMatrixElement G η f g) := by
  have hp : Continuous (fun t : ℝ => Complex.exp (-(η : ℂ) * ((|t| : ℝ) : ℂ))) := by fun_prop
  exact hp.mul ((innerSL ℂ g).continuous.comp (G.cont f))

private theorem damped_upper (η : ℝ) (f g : X) {t : ℝ} (ht : 0 ≤ t) :
    dampedMatrixElement G η f g t = @inner ℂ X _ g
      (Complex.exp (Complex.I * ((η : ℂ) * Complex.I) * (t : ℂ)) • G.U t f) := by
  rw [dampedMatrixElement, inner_smul_right, abs_of_nonneg ht]
  congr 2
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem damped_lower (η : ℝ) (f g : X) {t : ℝ} (ht : t ≤ 0) :
    dampedMatrixElement G η f g t = @inner ℂ X _ g
      (Complex.exp (Complex.I * (-(η : ℂ) * Complex.I) * (t : ℂ)) • G.U t f) := by
  rw [dampedMatrixElement, inner_smul_right, abs_of_nonpos ht, Complex.ofReal_neg]
  congr 2
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem dampedMatrixElement_integrable (η : ℝ) (hη : 0 < η) (f g : X) :
    Integrable (dampedMatrixElement G η f g) := by
  have hp : IntegrableOn (fun t : ℝ => @inner ℂ X _ g
      (Complex.exp (Complex.I * ((η : ℂ) * Complex.I) * (t : ℂ)) • G.U t f)) (Ioi 0) :=
    (damped_integrable G ((η : ℂ) * Complex.I) (by simpa using hη) f).const_inner g
  have hm : IntegrableOn (fun t : ℝ => @inner ℂ X _ g
      (Complex.exp (Complex.I * (-(η : ℂ) * Complex.I) * (t : ℂ)) • G.U t f)) (Iic 0) :=
    (damped_integrable_negative G (-(η : ℂ) * Complex.I)
      (by simpa using (neg_lt_zero.mpr hη)) f).const_inner g
  have hpos : IntegrableOn (dampedMatrixElement G η f g) (Ioi 0) := by
    apply hp.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact (damped_upper G η f g ht.le).symm
  have hneg : IntegrableOn (dampedMatrixElement G η f g) (Iic 0) := by
    apply hm.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Iic] with t ht
    exact (damped_lower G η f g ht).symm
  simpa only [Iic_union_Ioi, integrableOn_univ] using hneg.union hpos

private theorem phase_upper (η t w : ℝ) (ht : 0 ≤ t) :
    Complex.exp ((-2 * Real.pi * t * (-w) : ℝ) * Complex.I) *
      Complex.exp (-(η : ℂ) * ((|t| : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((2 * Real.pi * w : ℝ) : ℂ) + (η : ℂ) * Complex.I) * (t : ℂ)) := by
  rw [← Complex.exp_add, abs_of_nonneg ht]
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem phase_lower (η t w : ℝ) (ht : t ≤ 0) :
    Complex.exp ((-2 * Real.pi * t * (-w) : ℝ) * Complex.I) *
      Complex.exp (-(η : ℂ) * ((|t| : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((2 * Real.pi * w : ℝ) : ℂ) - (η : ℂ) * Complex.I) * (t : ℂ)) := by
  rw [← Complex.exp_add, abs_of_nonpos ht]
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The Fourier transform of the damped orbit is `-i` times the resolvent jump. -/
theorem fourierInv_dampedMatrixElement (η w : ℝ) (hη : 0 < η) (f g : X) :
    𝓕⁻ (dampedMatrixElement G η f g) w =
      (-Complex.I) * @inner ℂ X _ g (resolventJump A (2 * Real.pi * w) η f) := by
  let zp : ℂ := ((2 * Real.pi * w : ℝ) : ℂ) + (η : ℂ) * Complex.I
  let zm : ℂ := ((2 * Real.pi * w : ℝ) : ℂ) - (η : ℂ) * Complex.I
  have hp : 0 < zp.im := by simpa [zp] using hη
  have hm : zm.im < 0 := by simpa [zm] using (neg_lt_zero.mpr hη)
  let F := fun t : ℝ =>
    Complex.exp ((-2 * Real.pi * t * (-w) : ℝ) * Complex.I) * dampedMatrixElement G η f g t
  let P := fun t : ℝ => Complex.exp (Complex.I * zp * (t : ℂ)) • G.U t f
  let M := fun t : ℝ => Complex.exp (Complex.I * zm * (t : ℂ)) • G.U t f
  have hPI : IntegrableOn P (Ioi 0) := damped_integrable G zp hp f
  have hMI : IntegrableOn M (Iic 0) := damped_integrable_negative G zm hm f
  have hpeq : EqOn F (fun t => @inner ℂ X _ g (P t)) (Ioi 0) := by
    intro t ht
    dsimp [F, P, dampedMatrixElement]
    rw [inner_smul_right, ← mul_assoc, phase_upper η t w ht.le]
  have hmeq : EqOn F (fun t => @inner ℂ X _ g (M t)) (Iic 0) := by
    intro t ht
    dsimp [F, M, dampedMatrixElement]
    rw [inner_smul_right, ← mul_assoc, phase_lower η t w ht]
  have hFneg : IntegrableOn F (Iic 0) := by
    apply (hMI.const_inner g).congr
    filter_upwards [self_mem_ae_restrict measurableSet_Iic] with t ht
    exact (hmeq ht).symm
  have hFpos : IntegrableOn F (Ioi 0) := by
    apply (hPI.const_inner g).congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact (hpeq ht).symm
  have hpos : (∫ t : ℝ in Ioi 0, F t) =
      (-Complex.I) * @inner ℂ X _ g (halfLineResolvent A zp hp.ne' f) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpeq, integral_inner hPI g,
      laplace_eq_resolvent G zp hp f, inner_smul_right]
  have hneg : (∫ t : ℝ in Iic 0, F t) =
      Complex.I * @inner ℂ X _ g (halfLineResolvent A zm (ne_of_lt hm) f) := by
    rw [setIntegral_congr_fun measurableSet_Iic hmeq, integral_inner hMI g,
      laplace_eq_resolvent_negative G zm hm f, inner_smul_right]
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  change (∫ t : ℝ, F t) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi hFneg hFpos, hneg, hpos]
  have hJ : resolventJump A (2 * Real.pi * w) η =
      halfLineResolvent A zp hp.ne' - halfLineResolvent A zm (ne_of_lt hm) := by
    change totalResolvent A zp - totalResolvent A zm = _
    rw [totalResolvent_of_nonreal A zp hp.ne', totalResolvent_of_nonreal A zm (ne_of_lt hm)]
  rw [hJ, sub_apply, inner_sub_right]
  ring

/-- Lemma 1.3. For every sequence of positive heights tending to zero along
which the resolvent jumps are bounded on bounded energy sets and converge
pointwise to an integrable function, the matrix elements of the group are the
Fourier integral of the limit, for every real time. -/
theorem evolution_eq_boundary_jump (f g : X) (η : ℕ → ℝ) (hη : ∀ j, 0 < η j)
    (hη0 : Tendsto η atTop (𝓝 0)) (J : ℝ → ℂ) (hJ : Integrable J)
    (hcompact : ∀ R : ℝ, ∃ M : ℝ, ∀ᶠ j in atTop,
      ∀ E : ℝ, |E| ≤ R → ‖scalarJump A f g E (η j)‖ ≤ M)
    (hboundary : ∀ E : ℝ, Tendsto (fun j => scalarJump A f g E (η j)) atTop (𝓝 (J E)))
    (t : ℝ) :
    @inner ℂ _ _ g (G.U t f) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ E : ℝ, Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) * J E := by
  let F := fun j => dampedMatrixElement G (η j) f g
  let H := fun t => @inner ℂ _ _ g (G.U t f)
  let ρ := fun w : ℝ => -Complex.I * J ((-2*Real.pi)*w)
  have hF (j : ℕ) := continuous_dampedMatrixElement G (η j) f g
  have hi (j : ℕ) := dampedMatrixElement_integrable G (η j) (hη j) f g
  have hb (j : ℕ) (s : ℝ) : ‖F j s‖ ≤ ‖g‖ * ‖f‖ := by
    dsimp [F, dampedMatrixElement]
    rw [norm_mul, Complex.norm_exp]
    calc
      _ ≤ 1 * ‖@inner ℂ _ _ g (G.U s f)‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply Real.exp_le_one_iff.mpr
        simp
        exact mul_nonneg (hη j).le (abs_nonneg s)
      _ ≤ _ := by
        simpa only [one_mul, G.norm_eq] using norm_inner_le_norm (𝕜 := ℂ) g (G.U s f)
  have hH : Continuous H := (innerSL ℂ g).continuous.comp (G.cont f)
  have hlim (s : ℝ) : Tendsto (fun j => F j s) atTop (𝓝 (H s)) := by
    have h := ((hη0.ofReal.neg.mul_const ((|s| : ℝ) : ℂ)).cexp).mul_const (H s)
    simpa [F, H, dampedMatrixElement] using h
  have hspec (j : ℕ) (w : ℝ) : 𝓕 (F j) w =
      -Complex.I * scalarJump A f g ((-2*Real.pi)*w) (η j) := by
    have h := fourierInv_dampedMatrixElement G (η j) (-w) (hη j) f g
    rw [Real.fourierInv_eq_fourier_neg, neg_neg] at h
    simpa only [F, scalarJump, mul_neg, neg_mul] using h
  have hρ : Integrable ρ := (hJ.comp_mul_left' (by positivity : -2*Real.pi ≠ 0)).const_mul _
  have hcomp (R : ℝ) : ∃ M : ℝ, ∀ᶠ j in atTop, ∀ w : ℝ, |w| ≤ R → ‖𝓕 (F j) w‖ ≤ M := by
    obtain ⟨M,hM⟩ := hcompact (|-2*Real.pi| * R)
    refine ⟨M, ?_⟩
    filter_upwards [hM] with j hj
    intro w hw
    rw [hspec, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact hj _ ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hw (abs_nonneg _)))
  have hfreq (w : ℝ) : Tendsto (fun j => 𝓕 (F j) w) atTop (𝓝 (ρ w)) := by
    simpa only [hspec, ρ] using (hboundary ((-2*Real.pi)*w)).const_mul (-Complex.I)
  have he := MovingFourier.inversion_of_local_boundary F H ρ _ hF hi hb hH hlim hρ hcomp hfreq t
  change H t = _
  rw [he]
  let K := fun E : ℝ => Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) * J E
  calc
    _ = (-Complex.I) * ∫ w : ℝ, K ((-2*Real.pi)*w) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun w => by
        dsimp [MovingFourier.phase, ρ, K]
        have hp : (((2*Real.pi*w*t : ℝ) : ℂ) * Complex.I) =
            -Complex.I * (((-2*Real.pi*w : ℝ) : ℂ)) * (t : ℂ) := by push_cast; ring
        rw [hp]
        ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_inv, abs_mul, abs_of_pos Real.pi_pos,
        show |(-2:ℝ)|=2 by norm_num, Complex.real_smul]
      change _ = _ * ∫ E : ℝ, K E
      push_cast
      have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
      ring_nf
      simp [Complex.I_sq]

end ABCFormal.AbstractStone
