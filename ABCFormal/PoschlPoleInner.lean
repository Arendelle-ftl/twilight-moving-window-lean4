import ABCFormal.PoschlInner
import ABCFormal.PoschlPair

/-! The regular pole solution and its small-well projection carry no
exponential scale. Uniform bounds come directly from its complex ODE. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex MeasureTheory
open scoped Topology Interval

private theorem mv_norm {f f' : ℝ → ℂ} {R C : ℝ} (hR : 0 ≤ R)
    (hf : ∀ t ∈ Icc 0 R, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc 0 R, ‖f' t‖ ≤ C)
    {x : ℝ} (hx : x ∈ Icc 0 R) : ‖f x - f 0‖ ≤ C*x := by
  simpa only [sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] using
    ((convex_Icc (0:ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hf t ht).hasDerivWithinAt) hb (left_mem_Icc.mpr hR) hx)

/-- A small-interval estimate for the complex initial-value problem
u''=A u. It simultaneously controls both initial data, uniformly in A. -/
theorem regular_small_interval {A u v : ℝ → ℂ} {K R : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hKR : K*R^2 ≤ 1/4)
    (hc : ∀ x ∈ Icc 0 R, ‖A x‖ ≤ K)
    (hu0 : u 0=0) (hv0 : v 0=1)
    (hh : ∀ x ∈ Icc 0 R, HasDerivAt u (v x) x ∧ HasDerivAt v (A x*u x) x) :
    ∀ x ∈ Icc 0 R, ‖v x-1‖ ≤ 1/2 ∧ ‖u x-(x:ℂ)‖ ≤ x/2 := by
  have hC : ContinuousOn v (Icc 0 R) := fun x hx => (hh x hx).2.continuousAt.continuousWithinAt
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hR⟩ hC.norm
  let M := ‖v y‖
  have hM : 0 ≤ M := norm_nonneg _
  have hub {x : ℝ} (hx : x ∈ Icc 0 R) : ‖u x‖ ≤ M*R := by
    have h := mv_norm hR (fun z hz => (hh z hz).1) (fun z hz => hmax hz) hx
    rw [hu0,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx.2 hM)
  have hvb {x : ℝ} (hx : x ∈ Icc 0 R) : ‖v x-1‖ ≤ M/4 := by
    have h := mv_norm hR (fun z hz => (hh z hz).2)
      (C:=K*(M*R)) (fun z hz => (norm_mul _ _).le.trans
        (mul_le_mul (hc z hz) (hub hz) (norm_nonneg _) hK)) hx
    rw [hv0] at h
    calc
      _ ≤ K*(M*R)*x := h
      _ ≤ K*(M*R)*R := mul_le_mul_of_nonneg_left hx.2 (by positivity)
      _ = M*(K*R^2) := by ring
      _ ≤ M/4 := by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hKR hM
  have hM' : M ≤ 2 := by
    have h := norm_sub_norm_le (v y) (1:ℂ)
    rw [norm_one] at h
    change M-1 ≤ _ at h
    linarith [hvb hy]
  have hd {x : ℝ} (hx : x ∈ Icc 0 R) : ‖v x-1‖ ≤ 1/2 := by linarith [hvb hx]
  intro x hx
  refine ⟨hd hx,?_⟩
  have hh' := mv_norm (f:=fun t : ℝ => u t-(t:ℂ)) (f':=fun t => v t-1) hR
    (fun t ht => (hh t ht).1.sub Complex.ofRealCLM.hasDerivAt) (fun _ ht => hd ht) hx
  simpa [hu0,div_eq_mul_inv,mul_comm] using hh'

/-- One admissible inner radius, uniform in height and in every pole with |p|≤1/2. -/
def poleInnerRadius (c : ℝ) : ℝ :=
  1/(4*(1+(2*Real.exp 1/c)^2))

theorem poleInnerRadius_pos (c : ℝ) : 0 < poleInnerRadius c := by unfold poleInnerRadius; positivity

theorem cavity_small_interval {q c : ℝ} (hc : 0 < c) (hq : 0 < q) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    {u v : ℝ → ℂ} (hu : u 0=0) (hv : v 0=1)
    (hh : ∀ x : ℝ, HasDerivAt u (v x) x ∧ HasDerivAt v
      ((((q^2/Real.cosh (x-Real.log (c*q))^2:ℝ):ℂ)-p^2)*u x) x) :
    ∀ x ∈ Icc 0 (poleInnerRadius c), ‖v x-1‖ ≤ 1/2 ∧ ‖u x-(x:ℂ)‖ ≤ x/2 := by
  let K := 1+(2*Real.exp 1/c)^2
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [sq_nonneg (2*Real.exp 1/c)]
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hR := poleInnerRadius_pos c
  have hR1 : poleInnerRadius c ≤ 1 := (div_le_one (by positivity : 0<4*K)).mpr (by linarith)
  have hKR : K*(poleInnerRadius c)^2 ≤ 1/4 := by
    have hE : K*poleInnerRadius c = 1/4 := by change K*(1/(4*K))=1/4; field_simp
    rw [pow_two,← mul_assoc,hE]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR1 (by norm_num : 0 ≤ (1/4:ℝ))
  apply regular_small_interval hK0.le hR.le hKR _ hu hv (fun x _ => hh x)
  intro x hx
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_pow]
  have h := pow_le_pow_left₀ (norm_nonneg p) hp 2
  have hV := cavity_potential_bound (q:=q) hc hq (hx.2.trans hR1)
  dsimp [K]
  linarith

/-- Uniform explicit pointwise bound for the actual two-sheet regular
solution. It applies to every selected pole in the low-momentum disk. -/
theorem cavity_pairRegular_inner {c q : ℝ} (hc : 0 < c) (hq : 0 < q) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (hn : p ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 (poleInnerRadius c)) :
    ‖pairRegular (q^2) (Real.log (c*q)) p x-(x:ℂ)‖ ≤ x/2 := by
  obtain ⟨v,h0,h1,hd⟩ := pairRegular_spatial_IVP (sq_nonneg q) hp hn (Real.log (c*q))
  exact (cavity_small_interval hc hq hp h0 h1 hd x hx).2

/-- Dirichlet-normalized spatial projection of the numerator at a pole. -/
def poleInnerOverlap (q c L : ℝ) (ψ : ℝ → ℝ) (p : ℂ) :=
  ∫ x : ℝ in (0:ℝ)..L, pairRegular (q^2) (Real.log (c*q)) p x * (ψ x:ℂ)

end ABCFormal.PoschlSeries
