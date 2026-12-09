import ABCFormal.MovingUnitaryOperator

/-! The bounded resolvent at nonreal energies for any closed self-adjoint
operator on a complex Hilbert space. The half-line Schrödinger operators with
finite profiles and with measurable potentials are instances. -/
noncomputable section
open Filter Function Twilight
open scoped Topology
namespace ABCFormal.OperatorResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Realization (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  op : E →ₗ.[ℂ] E
  selfAdjoint : IsSelfAdjoint op
  closed : op.IsClosed

private theorem symmetric (A : Realization E) : A.op.IsFormalAdjoint A.op := by
  have h := LinearPMap.adjoint_isFormalAdjoint A.selfAdjoint.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp A.selfAdjoint] at h

/-- The actual operator H-z on precisely the domain of H. -/
def nonrealShiftHamiltonian (A : Realization E) (z : ℂ) :
    E →ₗ.[ℂ] E :=
  (-z • (LinearMap.id : E →ₗ[ℂ] E)) +ᵥ
    A.op

@[simp] theorem nonrealShiftHamiltonian_apply (A : Realization E) (z : ℂ)
    (u : (nonrealShiftHamiltonian A z).domain) :
    nonrealShiftHamiltonian A z u =
      A.op u - z • (u : E) := by
  change (-z) • (u : E) + _ = _
  change (-z) • (u : E) + A.op u = A.op u - z • (u : E)
  rw [neg_smul, sub_eq_add_neg, add_comm]

/-- Evaluate the shifted operator on a vector in the domain of the original operator. -/
theorem shift_apply_domain (A : Realization E) (z : ℂ) (u : A.op.domain) :
    nonrealShiftHamiltonian A z u = A.op u - z • (u : E) := nonrealShiftHamiltonian_apply A z u

/-- The imaginary-part estimate for the actual unbounded operator. -/
theorem nonrealShiftHamiltonian_coercive (A : Realization E) (z : ℂ)
    (u : (nonrealShiftHamiltonian A z).domain) :
    |z.im| * ‖(u : E)‖ ≤ ‖nonrealShiftHamiltonian A z u‖ := by
  let H := A.op
  have hs := symmetric A u u
  have hreal : (@inner ℂ E _ u (H u)).im = 0 := by
    have hc := inner_conj_symm (𝕜 := ℂ) (H u) (u : E)
    rw [hs] at hc
    have hh := congrArg Complex.im hc
    simp only [Complex.conj_im] at hh
    linarith
  change (@inner ℂ E _ u (A.op u)).im = 0 at hreal
  have hi : (@inner ℂ E _ u (nonrealShiftHamiltonian A z u)).im =
      -z.im * ‖(u : E)‖ ^ 2 := by
    rw [nonrealShiftHamiltonian_apply, inner_sub_right, inner_smul_right,
      Complex.sub_im, Complex.mul_im, hreal]
    have hi0 : (@inner ℂ E _ u u).im = 0 := inner_self_im (𝕜 := ℂ) (u : E)
    have hre : (@inner ℂ E _ u u).re = ‖(u : E)‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (u : E)).symm
    rw [hi0, hre]
    ring
  have hb := (Complex.abs_im_le_norm
    (@inner ℂ E _ u (nonrealShiftHamiltonian A z u))).trans
      (norm_inner_le_norm (𝕜 := ℂ) (u : E)
        (nonrealShiftHamiltonian A z u))
  simp only [hi, abs_mul, abs_neg, abs_pow, abs_norm] at hb
  by_cases hu : ‖(u : E)‖ = 0
  · simp [hu]
  have hx : 0 < ‖(u : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
  nlinarith

theorem nonrealShiftHamiltonian_inverse_bound (A : Realization E) {z : ℂ} (hz : z.im ≠ 0)
    (u : (nonrealShiftHamiltonian A z).domain) :
    ‖(u : E)‖ ≤ (1 / |z.im|) * ‖nonrealShiftHamiltonian A z u‖ := by
  have hpos : 0 < |z.im| := abs_pos.mpr hz
  have h := nonrealShiftHamiltonian_coercive A z u
  have hh : ‖(u : E)‖ ≤ ‖nonrealShiftHamiltonian A z u‖ / |z.im| :=
    (le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using h)
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hh

/-- A positive lower bound for the shifted graph operator. -/
def ShiftBound (A : Realization E) (z : ℂ) (δ : ℝ) :=
  ∀ u : (nonrealShiftHamiltonian A z).domain,
    ‖(u : E)‖ ≤ (1/δ)*‖nonrealShiftHamiltonian A z u‖

theorem shift_injective (A : Realization E) {z : ℂ} {δ : ℝ} (hB : ShiftBound A z δ) :
    Injective (nonrealShiftHamiltonian A z) := by
  intro u v huv
  have hb := hB (u - v)
  have he : nonrealShiftHamiltonian A z (u - v) = 0 := by
    change (nonrealShiftHamiltonian A z).toFun (u - v) = 0
    rw [map_sub]
    change nonrealShiftHamiltonian A z u - nonrealShiftHamiltonian A z v = 0
    exact sub_eq_zero.mpr huv
  rw [he, norm_zero, mul_zero] at hb
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))))

theorem shift_range_closed (A : Realization E) {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hB : ShiftBound A z δ) :
    IsClosed (Set.range (nonrealShiftHamiltonian A z)) := by
  apply IsSeqClosed.isClosed
  intro v y hv hlim
  choose u hu using hv
  have hdist (m n : ℕ) : dist (u m : E) (u n : E) ≤
      (1 / δ) * dist (v m) (v n) := by
    have hb := hB (u m - u n)
    change ‖(u m : E) - (u n : E)‖ ≤
      (1 / δ) * ‖(nonrealShiftHamiltonian A z).toFun (u m - u n)‖ at hb
    rw [map_sub] at hb
    change ‖(u m : E) - (u n : E)‖ ≤
      (1 / δ) * ‖nonrealShiftHamiltonian A z (u m) -
        nonrealShiftHamiltonian A z (u n)‖ at hb
    simpa only [hu, dist_eq_norm] using hb
  have hucauchy : CauchySeq (fun n => (u n : E)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq
      (ε * δ) (mul_pos hε hδ)
    refine ⟨N, fun m hm n hn => (hdist m n).trans_lt ?_⟩
    calc
      _ < (1 / δ) * (ε * δ) :=
        mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
      _ = ε := by field_simp
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hucauchy
  have hHn (n : ℕ) : A.op (u n) =
      v n + z • (u n : E) := by
    have h := hu n
    rw [nonrealShiftHamiltonian_apply] at h
    exact sub_eq_iff_eq_add.mp h
  have hHlim : Tendsto (fun n => A.op (u n))
      atTop (𝓝 (y + z • x)) := by simpa only [hHn] using hlim.add (hx.const_smul z)
  have hp : (x, y + z • x) ∈ (A.op).graph :=
    (A.closed).mem_of_tendsto (hx.prodMk_nhds hHlim)
      (Eventually.of_forall fun n => (A.op).mem_graph (u n))
  obtain ⟨w, hw, hHw⟩ := ((A.op).mem_graph_iff).mp hp
  refine ⟨w, ?_⟩
  change (w : E) = x at hw
  change A.op w = y + z • x at hHw
  exact (shift_apply_domain A z w).trans (by rw [hHw, hw, add_sub_cancel_right])

theorem shift_surjective (A : Realization E) {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hB : ShiftBound A z δ) (hB' : ShiftBound A (star z) δ) :
    Surjective (nonrealShiftHamiltonian A z) := by
  let H := A.op
  let S := nonrealShiftHamiltonian A z
  let R := LinearMap.range S.toFun
  have horth : Rᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    have ho (u : H.domain) : @inner ℂ E _ y (S u) = 0 := by
      apply inner_eq_zero_symm.mp
      exact (R.mem_orthogonal y).mp hy (S u) ⟨u, rfl⟩
    have hpair (u : H.domain) :
        @inner ℂ E _ (star z • y) u =
          @inner ℂ E _ y (H u) := by
      have h := (congrArg (fun t : E => @inner ℂ E _ y t) (shift_apply_domain A z u)).symm.trans (ho u)
      change @inner ℂ E _ y (A.op u - z • (u : E)) = 0 at h
      rw [inner_sub_right, inner_smul_right] at h
      rw [inner_smul_left]
      change star (star z) * _ = _
      rw [star_star]
      exact (sub_eq_zero.mp h).symm
    have hyd : y ∈ H.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists y ⟨star z • y, hpair⟩
    have hye : H.adjoint ⟨y, hyd⟩ = star z • y :=
      LinearPMap.adjoint_apply_eq (A.selfAdjoint.dense_domain)
        ⟨y, hyd⟩ hpair
    have hself : H.adjoint = H :=
      LinearPMap.isSelfAdjoint_def.mp (A.selfAdjoint)
    have hydH : y ∈ H.domain := by simpa only [hself] using hyd
    have hyeH : H ⟨y, hydH⟩ = star z • y := by
      have hle : H.adjoint ≤ H := le_of_eq hself
      exact (hle.2 rfl).symm.trans hye
    have hb := hB' ⟨y, hydH⟩
    have he : nonrealShiftHamiltonian A (star z) ⟨y, hydH⟩ = 0 :=
      (shift_apply_domain A (star z) ⟨y, hydH⟩).trans (sub_eq_zero.mpr hyeH)
    rw [he, norm_zero, mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  have hR : Dense (R : Set E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Submodule.topologicalClosure_eq_top_iff.mpr horth)
  intro f
  have hclosed : IsClosed (R : Set E) :=
    shift_range_closed A hδ hB
  exact closure_minimal (fun _ h => h) hclosed (hR f)

theorem nonrealShiftHamiltonian_injective (A : Realization E) {z : ℂ} (hz : z.im ≠ 0) :
    Injective (nonrealShiftHamiltonian A z) :=
  shift_injective A (nonrealShiftHamiltonian_inverse_bound A hz)

theorem nonrealShiftHamiltonian_surjective (A : Realization E) {z : ℂ} (hz : z.im ≠ 0) :
    Surjective (nonrealShiftHamiltonian A z) :=
  shift_surjective A (abs_pos.mpr hz) (nonrealShiftHamiltonian_inverse_bound A hz) (fun u => by
    have hs : (star z).im ≠ 0 := neg_ne_zero.mpr hz
    have h := nonrealShiftHamiltonian_inverse_bound A hs u
    change ‖(u : E)‖ ≤ (1/|-z.im|) * _ at h
    simpa only [abs_neg] using h)

/-- The inverse takes values in the actual operator domain. -/
def halfLineResolventDomain (A : Realization E) (z : ℂ) (hz : z.im ≠ 0) :
    E →ₗ[ℂ] (A.op).domain :=
  (LinearEquiv.ofBijective (nonrealShiftHamiltonian A z).toFun
    ⟨nonrealShiftHamiltonian_injective A hz,
      nonrealShiftHamiltonian_surjective A hz⟩).symm.toLinearMap

theorem halfLineResolventDomain_right_inverse (A : Realization E) (z : ℂ) (hz : z.im ≠ 0)
    (f : E) :
    nonrealShiftHamiltonian A z (halfLineResolventDomain A z hz f) = f :=
  (LinearEquiv.ofBijective (nonrealShiftHamiltonian A z).toFun
    ⟨nonrealShiftHamiltonian_injective A hz,
      nonrealShiftHamiltonian_surjective A hz⟩).apply_symm_apply f

theorem halfLineResolventDomain_left_inverse (A : Realization E) (z : ℂ) (hz : z.im ≠ 0)
    (u : (A.op).domain) :
    halfLineResolventDomain A z hz (nonrealShiftHamiltonian A z u) = u :=
  (LinearEquiv.ofBijective (nonrealShiftHamiltonian A z).toFun
    ⟨nonrealShiftHamiltonian_injective A hz,
      nonrealShiftHamiltonian_surjective A hz⟩).symm_apply_apply u

theorem halfLineResolventDomain_norm_le (A : Realization E) (z : ℂ) (hz : z.im ≠ 0)
    (f : E) :
    ‖(halfLineResolventDomain A z hz f : E)‖ ≤
      (1 / |z.im|) * ‖f‖ := by
  have h := nonrealShiftHamiltonian_inverse_bound A hz
    (halfLineResolventDomain A z hz f)
  rwa [halfLineResolventDomain_right_inverse] at h

/-- The actual bounded resolvent (H-z)⁻¹. -/
def halfLineResolvent (A : Realization E) (z : ℂ) (hz : z.im ≠ 0) :
    E →L[ℂ] E :=
  ((A.op).domain.subtype.comp
    (halfLineResolventDomain A z hz)).mkContinuous (1 / |z.im|)
      (halfLineResolventDomain_norm_le A z hz)

theorem halfLineResolvent_norm_le (A : Realization E) (z : ℂ) (hz : z.im ≠ 0) :
    ‖halfLineResolvent A z hz‖ ≤ 1 / |z.im| := by
  apply LinearMap.mkContinuous_norm_le
  positivity

@[simp] theorem halfLineResolvent_apply (A : Realization E) (z : ℂ) (hz : z.im ≠ 0)
    (f : E) :
    halfLineResolvent A z hz f =
      (halfLineResolventDomain A z hz f : E) := rfl

/-- The inverse solves the equation for the actual closed Hamiltonian. -/
theorem halfLineResolvent_equation (A : Realization E) (z : ℂ) (hz : z.im ≠ 0)
    (f : E) :
    A.op (halfLineResolventDomain A z hz f) -
      z • halfLineResolvent A z hz f = f := by
  exact (shift_apply_domain A z (halfLineResolventDomain A z hz f)).symm.trans
    (halfLineResolventDomain_right_inverse A z hz f)

/-- Any solution in the actual operator domain equals this resolvent value. -/
theorem halfLineResolvent_unique (A : Realization E) (z : ℂ) (hz : z.im ≠ 0)
    (f : E) (u : (A.op).domain)
    (hu : A.op u - z • (u : E) = f) :
    halfLineResolvent A z hz f = (u : E) := by
  have he : nonrealShiftHamiltonian A z u = f := (shift_apply_domain A z u).trans hu
  rw [← he, halfLineResolvent_apply, halfLineResolventDomain_left_inverse]

/-- Resolvent identity, as an equality of actual bounded operators. -/
theorem halfLineResolvent_identity (A : Realization E) (z w : ℂ)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    halfLineResolvent A z hz - halfLineResolvent A w hw =
      (z - w) • ((halfLineResolvent A z hz).comp
        (halfLineResolvent A w hw)) := by
  apply ContinuousLinearMap.ext
  intro f
  change halfLineResolvent A z hz f - halfLineResolvent A w hw f =
    (z - w) • halfLineResolvent A z hz (halfLineResolvent A w hw f)
  have he := halfLineResolvent_equation A w hw f
  have hcross : halfLineResolvent A z hz
      (f + (w - z) • halfLineResolvent A w hw f) =
        halfLineResolvent A w hw f := by
    apply halfLineResolvent_unique A z hz _ (halfLineResolventDomain A w hw f)
    have hH := sub_eq_iff_eq_add.mp he
    rw [hH]
    change f + w • halfLineResolvent A w hw f -
      z • halfLineResolvent A w hw f = _
    module
  calc
    _ = halfLineResolvent A z hz f - halfLineResolvent A z hz
        (f + (w - z) • halfLineResolvent A w hw f) :=
      congrArg (fun v => halfLineResolvent A z hz f - v) hcross.symm
    _ = _ := by
      rw [map_add, map_smul]
      module

end ABCFormal.OperatorResolvent
