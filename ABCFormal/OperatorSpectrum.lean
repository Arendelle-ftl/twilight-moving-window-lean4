import ABCFormal.OperatorResolvent

/-!
# The spectrum of a closed self-adjoint operator and its lower edge

A complex number `z` lies in the resolvent set of a linear operator `H` when `H - z`
maps the domain bijectively onto the space with a bounded inverse; the graph
condition below expresses this. The spectrum is the complement. For a closed
self-adjoint operator the spectrum is real. A lower bound `⟨u, Hu⟩ ≥ e‖u‖²` on the
domain puts the spectrum in `[e,∞)`, and an eigenvector with eigenvalue `e` then
makes `e` the minimum of the spectrum (Teschl, *Mathematical Methods in Quantum
Mechanics*, 2nd ed., Theorems 2.19 and 2.20).
-/

noncomputable section
open Filter Function
open scoped Topology
namespace ABCFormal.OperatorResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The resolvent set: there is a bounded operator `R` such that `(H - z)u = f`
holds for `u` in the domain exactly when `u = R f`. -/
def opResolventSet (T : E →ₗ.[ℂ] E) : Set ℂ :=
  {z | ∃ R : E →L[ℂ] E, ∀ f u : E, (u, z • u + f) ∈ T.graph ↔ u = R f}

/-- The spectrum is the complement of the resolvent set. -/
def opSpectrum (T : E →ₗ.[ℂ] E) : Set ℂ := (opResolventSet T)ᶜ

omit [CompleteSpace E] in
/-- An eigenvalue belongs to the spectrum. -/
theorem eigenvalue_mem_opSpectrum (T : E →ₗ.[ℂ] E) {z : ℂ} (v : T.domain)
    (hv : (v : E) ≠ 0) (h : T v = z • (v : E)) : z ∈ opSpectrum T := by
  rintro ⟨R, hR⟩
  have hg : ((v : E), z • (v : E) + 0) ∈ T.graph :=
    T.mem_graph_iff.mpr ⟨v, rfl, by simpa using h⟩
  exact hv (((hR 0 _).mp hg).trans (map_zero R))

/-- Lower bounds for `H - z` and `H - z̄` put `z` in the resolvent set. -/
theorem mem_opResolventSet_of_shiftBound (A : Realization E) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hB : ShiftBound A z δ) (hB' : ShiftBound A (star z) δ) : z ∈ opResolventSet A.op := by
  have bij : Bijective (nonrealShiftHamiltonian A z) :=
    ⟨shift_injective A hB, shift_surjective A hδ hB hB'⟩
  let L := (LinearEquiv.ofBijective (nonrealShiftHamiltonian A z).toFun bij).symm
  have hright (f : E) : nonrealShiftHamiltonian A z (L f) = f :=
    (LinearEquiv.ofBijective (nonrealShiftHamiltonian A z).toFun bij).apply_symm_apply f
  have hleft (u : (A.op).domain) : L (nonrealShiftHamiltonian A z u) = u :=
    (LinearEquiv.ofBijective (nonrealShiftHamiltonian A z).toFun bij).symm_apply_apply u
  have hbound (f : E) : ‖((A.op).domain.subtype.comp L.toLinearMap) f‖ ≤ (1 / δ) * ‖f‖ := by
    have h := hB (L f)
    rwa [hright] at h
  let R : E →L[ℂ] E := ((A.op).domain.subtype.comp L.toLinearMap).mkContinuous (1 / δ) hbound
  refine ⟨R, fun f u => ⟨fun hg => ?_, ?_⟩⟩
  · obtain ⟨v, hv, H⟩ := (A.op).mem_graph_iff.mp hg
    have hv' : (v : E) = u := hv
    have H' : A.op v = z • u + f := H
    have eq : nonrealShiftHamiltonian A z v = f := by
      rw [shift_apply_domain A z v, H', hv', add_sub_cancel_left]
    change u = ((L f : (A.op).domain) : E)
    rw [← eq, hleft, hv']
  · rintro rfl
    refine (A.op).mem_graph_iff.mpr ⟨L f, rfl, ?_⟩
    have h := hright f
    rw [nonrealShiftHamiltonian_apply] at h
    change A.op (L f) = z • ((L f : (A.op).domain) : E) + f
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- The spectrum of a closed self-adjoint operator is real. -/
theorem opSpectrum_im (A : Realization E) {z : ℂ} (hz : z ∈ opSpectrum A.op) : z.im = 0 := by
  by_contra h
  apply hz
  refine mem_opResolventSet_of_shiftBound A (abs_pos.mpr h)
    (nonrealShiftHamiltonian_inverse_bound A h) fun u => ?_
  have hs : (star z).im ≠ 0 := neg_ne_zero.mpr h
  have h' := nonrealShiftHamiltonian_inverse_bound A hs u
  change ‖(u : E)‖ ≤ (1 / |-z.im|) * _ at h'
  simpa only [abs_neg] using h'

/-- A lower bound of the quadratic form puts the spectrum in `[e,∞)`
(Teschl, Theorem 2.19). -/
theorem opSpectrum_ge (A : Realization E) {e : ℝ}
    (hlow : ∀ u : (A.op).domain, e * ‖(u : E)‖ ^ 2 ≤ (@inner ℂ E _ (u : E) (A.op u)).re)
    {z : ℂ} (hz : z ∈ opSpectrum A.op) : z.im = 0 ∧ e ≤ z.re := by
  have him := opSpectrum_im A hz
  refine ⟨him, le_of_not_gt fun hlt => hz ?_⟩
  have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  have hδ : 0 < e - z.re := sub_pos.mpr hlt
  have hB : ShiftBound A z (e - z.re) := by
    intro u
    have h1 := hlow u
    have hre : (@inner ℂ E _ (u : E) (u : E)).re = ‖(u : E)‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (u : E)).symm
    have h2 : (@inner ℂ E _ (u : E) (nonrealShiftHamiltonian A z u)).re =
        (@inner ℂ E _ (u : E) (A.op u)).re - z.re * ‖(u : E)‖ ^ 2 := by
      rw [nonrealShiftHamiltonian_apply, inner_sub_right, inner_smul_right, Complex.sub_re,
        Complex.mul_re, him, zero_mul, sub_zero, hre]
    have h3 := re_inner_le_norm (𝕜 := ℂ) (u : E) (nonrealShiftHamiltonian A z u)
    change (@inner ℂ E _ (u : E) (nonrealShiftHamiltonian A z u)).re ≤ _ at h3
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
    by_cases hu : ‖(u : E)‖ = 0
    · rw [hu, zero_mul]
      exact norm_nonneg _
    · have hpos : 0 < ‖(u : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
      nlinarith
  have hstar : star z = z := by
    rw [hzr]
    exact Complex.conj_ofReal _
  have hB' : ShiftBound A (star z) (e - z.re) := by rw [hstar]; exact hB
  exact mem_opResolventSet_of_shiftBound A hδ hB hB'

/-- **The lower edge of the spectrum.** If `⟨u, Hu⟩ ≥ e‖u‖²` on the domain and `e` is an
eigenvalue, then `e` belongs to the spectrum and every point of the spectrum is real and
at least `e`; that is, `e = min σ(H)` (Teschl, Theorem 2.20). -/
theorem opSpectrum_min (A : Realization E) {e : ℝ}
    (hlow : ∀ u : (A.op).domain, e * ‖(u : E)‖ ^ 2 ≤ (@inner ℂ E _ (u : E) (A.op u)).re)
    (v : (A.op).domain) (hv : (v : E) ≠ 0) (heig : A.op v = (e : ℂ) • (v : E)) :
    (e : ℂ) ∈ opSpectrum A.op ∧ ∀ z ∈ opSpectrum A.op, z.im = 0 ∧ e ≤ z.re :=
  ⟨eigenvalue_mem_opSpectrum A.op v hv heig, fun _ hz => opSpectrum_ge A hlow hz⟩

/-- The same statement as a least element of the real parts of the spectrum. -/
theorem opSpectrum_isLeast (A : Realization E) {e : ℝ}
    (hlow : ∀ u : (A.op).domain, e * ‖(u : E)‖ ^ 2 ≤ (@inner ℂ E _ (u : E) (A.op u)).re)
    (v : (A.op).domain) (hv : (v : E) ≠ 0) (heig : A.op v = (e : ℂ) • (v : E)) :
    IsLeast (Complex.re '' opSpectrum A.op) e := by
  obtain ⟨hmem, hge⟩ := opSpectrum_min A hlow v hv heig
  exact ⟨⟨e, hmem, Complex.ofReal_re e⟩, fun r ⟨z, hz, hr⟩ => hr ▸ (hge z hz).2⟩

end ABCFormal.OperatorResolvent
