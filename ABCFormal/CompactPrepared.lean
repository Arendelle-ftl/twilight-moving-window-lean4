import ABCFormal.AnalyticTransfer
import ABCFormal.CompactKernel

/-! The canonical transfer matrix closes the hypotheses of the matched Green
kernel for a continuous compact barrier. A real nonnegative preparation has
strictly positive threshold projection whenever it is positive somewhere
inside its support interval. All energy integrals below are actual local
windows of the real Fourier integral. -/
noncomputable section
namespace ABCFormal.Compact
open Set Filter Complex MeasureTheory
open scoped Topology Interval

/-- Propagation of the two canonical Cauchy data by the constructed Picard series. -/
def canonicalTransfer {V : ℝ→ℝ} (hV : Continuous V) : Transfer V where
  s z x := (regularTransfer V z x).1
  ds z x := (regularTransfer V z x).2
  c z x := (initialTransfer V (1,0) z x).1
  dc z x := (initialTransfer V (1,0) z x).2
  initial z := by simp [regularTransfer_zero hV,initialTransfer_zero hV]
  ode z x := by
    have hs := regularTransfer_derivative hV z x
    have hc := initialTransfer_derivative hV ((1,0):ℂ × ℂ) z x
    exact ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hs,
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hs,
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hc,
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hc⟩
  analytic z x hx :=
    ⟨((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (regularTransfer_analytic hV z hx),
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (regularTransfer_analytic hV z hx)⟩
  joint := (regularTransfer_continuous hV).fst

namespace Transfer
variable {V : ℝ→ℝ} (T : Transfer V)

private theorem eq_start {g : ℝ→ℂ} {R x : ℝ} (hd : ∀ y, R ≤ y → HasDerivAt g 0 y) (hx : R ≤ x) :
    g x = g R := by
  have h := (convex_Ici R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hd y hy).hasDerivWithinAt) (fun _ _ => (norm_zero.le : ‖(0:ℂ)‖ ≤ 0))
    (self_mem_Ici (a:=R)) hx
  apply sub_eq_zero.mp
  simpa using h

/-- The right-matched solution literally equals the free outgoing plane wave
on the half-line beyond the support of the barrier. -/
theorem outgoing_free_exterior {R : ℝ} (hV : ∀ x, R ≤ x → V x = 0) (p : ℂ) {x : ℝ} (hx : R ≤ x) :
    T.outgoing R p x = Complex.exp (I*p*((x:ℂ)-R)) := by
  let u := T.outgoing R p
  let d := fun y => T.dc (p^2) y*T.F R p+T.ds (p^2) y*(I*p*T.c (p^2) R-T.dc (p^2) R)
  let e := fun y : ℝ => Complex.exp (I*p*((y:ℂ)-R))
  have he (y : ℝ) : HasDerivAt e ((I*p)*e y) y := by
    have h := (((hasDerivAt_id (y:ℂ)).sub_const (R:ℂ)).const_mul (I*p)).cexp
    convert h.comp_ofReal using 1 <;> first | rfl | (simp only [e, id_eq, mul_one]; ring)
  have hu (y : ℝ) : HasDerivAt u (d y) y :=
    ((T.ode (p^2) y).2.2.1.mul_const _).add ((T.ode (p^2) y).1.mul_const _)
  have hd (y : ℝ) (hy : R ≤ y) : HasDerivAt d (-p^2*u y) y := by
    have h := ((T.ode (p^2) y).2.2.2.mul_const (T.F R p)).add
      ((T.ode (p^2) y).2.1.mul_const (I*p*T.c (p^2) R-T.dc (p^2) R))
    rw [hV y hy, Complex.ofReal_zero,zero_sub] at h
    exact h.congr_deriv (by dsimp [u,outgoing]; ring)
  have he0 (y : ℝ) : e y ≠ 0 := Complex.exp_ne_zero _
  have heR : e R=1 := by simp [e]
  obtain ⟨huR,hdR⟩ := T.outgoing_terminal R p
  have hvR : d R=I*p := (hu R).unique hdR
  have hD (y : ℝ) (hy : R ≤ y) : d y = (I*p)*u y := by
    let g := fun t => e t*(d t-(I*p)*u t)
    have hg (t : ℝ) (ht : R≤t) : HasDerivAt g 0 t := by
      apply ((he t).mul ((hd t ht).sub ((hu t).const_mul (I*p)))).congr_deriv
      simp only [Pi.sub_apply]
      linear_combination (norm:=ring) -(e t*u t)*p^2*I_sq
    have h := eq_start hg hy
    change e y*(d y-I*p*u y) = e R*(d R-I*p*u R) at h
    rw [heR, hvR, show u R=1 from huR,mul_one,sub_self,mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (he0 y))
  have hg (t : ℝ) (ht : R≤t) : HasDerivAt (fun y => u y/e y) 0 t := by
    apply ((hu t).div (he t) (he0 t)).congr_deriv
    rw [hD t ht]; ring
  have h := eq_start hg hx
  simp only [heR,div_one,show u R=1 from huR] at h
  exact (div_eq_iff (he0 x)).mp h |>.trans (one_mul _)

end Transfer

/-- Energy-dependent overlap of a real spatial preparation with the regular wave. -/
def compactOverlap {V : ℝ→ℝ} (hV : Continuous V) (L : ℝ) (ψ : ℝ→ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in (0:ℝ)..L, (canonicalTransfer hV).s z x*(ψ x:ℂ)

theorem compactOverlap_analytic {V : ℝ→ℝ} (hV : Continuous V) {L : ℝ} (hL : 0 ≤ L)
    {ψ : ℝ→ℝ} (hψ : Continuous ψ) (z : ℂ) : AnalyticAt ℂ (compactOverlap hV L ψ) z := by
  apply analytic_integral_positive (f:=fun p x => (canonicalTransfer hV).s p x*(ψ x:ℂ))
    ((canonicalTransfer hV).joint.mul (Complex.continuous_ofReal.comp (hψ.comp continuous_snd))) _ z hL
  intro t k
  exact (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp
    (initialTransfer_analytic hV (0,1) k t)).mul analyticAt_const

theorem compactOverlap_zero_re_pos {V : ℝ→ℝ} (hV : Continuous V) (hpos : ∀ x, 0≤x → 0≤V x)
    {L : ℝ} (hL : 0 < L) {ψ : ℝ→ℝ} (hψ : Continuous ψ)
    (hn : ∀ x ∈ Icc 0 L, 0 ≤ ψ x) (hp : ∃ x ∈ Ioo 0 L, 0 < ψ x) :
    0 < (compactOverlap hV L ψ 0).re := by
  let T := canonicalTransfer hV
  let f := fun x => T.s 0 x*(ψ x:ℂ)
  have hc : Continuous f :=
    (T.joint.comp (continuous_const.prodMk continuous_id)).mul (Complex.continuous_ofReal.comp hψ)
  have hsp (x : ℝ) (hx : 0 < x) : 0 < (T.s 0 x).re :=
    hx.trans_le ((T.real_zero_solution.lower_bounds hpos x hx.le).1)
  change 0 < (∫ x : ℝ in (0:ℝ)..L, f x).re
  rw [intervalIntegral.integral_of_le hL.le]
  change 0 < RCLike.re (∫ x : ℝ in Ioc 0 L, f x)
  rw [← integral_re (hc.intervalIntegrable 0 L).1,← intervalIntegral.integral_of_le hL.le]
  apply intervalIntegral.integral_pos hL (Complex.continuous_re.comp hc).continuousOn 
  · intro x hx
    simpa [f,Complex.mul_re] using mul_nonneg (hsp x hx.1).le (hn x ⟨hx.1.le,hx.2⟩)
  · obtain ⟨x,hx,hpx⟩ := hp
    exact ⟨x,⟨hx.1.le,hx.2.le⟩,by simpa [f,Complex.mul_re] using mul_pos (hsp x hx.1) hpx⟩

def compactSurvival {V : ℝ→ℝ} (hV : Continuous V) (R L : ℝ) (ψ : ℝ→ℝ) (z : ℂ) : ℂ :=
  compactOverlap hV L ψ z ^ 2 / ((Real.pi:ℂ)*(canonicalTransfer hV).delta R z)

theorem compact_prepared_endpoint {V : ℝ→ℝ} (hV : Continuous V) (hpos : ∀ x, 0≤x → 0≤V x)
    {L R : ℝ} (hL : 0 < L) (hLR : L ≤ R) (hfree : ∀ x, R ≤ x → V x = 0)
    {ψ : ℝ→ℝ} (hψ : Continuous ψ) (hn : ∀ x ∈ Icc 0 L, 0 ≤ ψ x) (hp : ∃ x ∈ Ioo 0 L, 0 < ψ x) :
    let T := canonicalTransfer hV
    let A := compactSurvival hV R L ψ
    (∀ p x, R ≤ x → T.outgoing R p x = Complex.exp (I*p*((x:ℂ)-R))) ∧
    (∀ p x y, x ∈ Icc 0 R → y ∈ Icc 0 R → T.delta R (p^2) ≠ 0 →
      (T.green R p x y-T.green R (-p) x y)/(2*(Real.pi:ℂ)*I)=p*T.density R x y (p^2)) ∧
    fourierLead (A 0) ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ε →
      Tendsto (fun t : ℝ => t^(3/2:ℝ) • windowFourier A ℓ t) atTop (𝓝 (fourierLead (A 0))) := by
  let T := canonicalTransfer hV
  have hR := hL.le.trans hLR
  have hd := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (T.delta_zero_ne hpos hR)
  have hn0 : compactOverlap hV L ψ 0 ≠ 0 := by
    intro h; have hh := compactOverlap_zero_re_pos hV hpos hL hψ hn hp
    rw [h] at hh; exact lt_irrefl _ hh
  refine ⟨fun p _ hx => T.outgoing_free_exterior hfree p hx,
    fun p x y _ _ => T.green_jump R x y p,
    (fourierLead_ne_zero_iff _).mpr (div_ne_zero (pow_ne_zero 2 hn0) hd),?_⟩
  exact fourier_analytic_endpoint (((compactOverlap_analytic hV hL.le hψ 0).pow 2).div
    (analyticAt_const.mul (T.delta_analytic hR 0)) hd)

end ABCFormal.Compact
