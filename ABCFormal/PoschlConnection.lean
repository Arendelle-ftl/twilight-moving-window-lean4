import ABCFormal.PoschlGreen
import ABCFormal.PoschlConfluence

/-! Connection of the two reflected waves with the outgoing half-line wall
determinant. All coefficients are computed from the actual Jost Cauchy data
at the crest. This identity is convenient even without a Gamma evaluation. -/
noncomputable section
namespace ABCFormal.PoschlSeries

def crestConnection (g B : ℝ) (p t : ℂ) : ℂ :=
  rightJost g B p B * (-rightJostSlope g B t B) - rightJostSlope g B p B * rightJost g B t B

private def mixedW (g B : ℝ) (p t : ℂ) (x : ℝ) : ℂ :=
  rightJost g B p x * (-rightJostSlope g B t (2*B-x)) -
    rightJostSlope g B p x * rightJost g B t (2*B-x)

private theorem reflected {f : ℝ → ℂ} {B x : ℝ} {d : ℂ} (h : HasDerivAt f d (2*B-x)) :
    HasDerivAt (fun y : ℝ => f (2*B-y)) (-d) x := by
  have hr : HasDerivAt (fun y : ℝ => 2*B-y) (-1) x := by
    simpa only [zero_sub, id_eq] using (hasDerivAt_const x (2*B)).fun_sub (hasDerivAt_id x)
  simpa only [Function.comp_def,neg_smul,one_smul] using h.scomp x hr

private theorem mixedW_constant {g : ℝ} (hg : 0≤g) {p t : ℂ}
    (hp : ‖p‖≤1/2) (ht : ‖t‖≤1/2) (h2 : t^2=p^2) (B x : ℝ) :
    mixedW g B p t x = crestConnection g B p t := by
  have hd (y : ℝ) : HasDerivAt (mixedW g B p t) 0 y := by
    have hr := rightJost_hasDerivAt hg hp B y
    have hr' := rightJostSlope_hasDerivAt hg hp B y
    have hl := reflected (rightJost_hasDerivAt hg ht B (2*B-y))
    have hl' := (reflected (rightJostSlope_hasDerivAt hg ht B (2*B-y))).neg
    refine ((hr.mul hl').sub (hr'.mul hl)).congr_deriv ?_
    rw [h2,show 2*B-y-B=-(y-B) by ring,Real.cosh_neg,Pi.neg_apply]
    ring
  have h := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) x B
  simpa only [mixedW,show 2*B-B=B by ring,crestConnection] using h

/-- Exact two-wave connection. At p≠0, vanishing of the right hand side is
precisely the outgoing half-line resonance condition at position x. -/
theorem two_wave_connection {g : ℝ} (hg : 0≤g) {p : ℂ} (hp : ‖p‖≤1/2) (B x : ℝ) :
    (2*Complex.I*p)*rightJost g B p x =
      crestConnection g B p (-p)*rightJost g B p (2*B-x) -
      crestConnection g B p p*rightJost g B (-p) (2*B-x) := by
  have hm : ‖-p‖≤1/2 := by simpa using hp
  rw [← mixedW_constant hg hp hm (neg_sq _) B x,← mixedW_constant hg hp hp rfl B x]
  unfold mixedW
  linear_combination -rightJost g B p x * (opposite_jost_W hg hp B (2*B-x))

def reflectedFactor (g B : ℝ) (p : ℂ) : ℂ := profile g p (wallArgument (-B) 0)

theorem determinant_connection {g : ℝ} (hg : 0≤g) {p : ℂ} (hp : ‖p‖≤1/2) (B : ℝ) :
    (2*Complex.I*p)*rightJost g B p 0 =
      crestConnection g B p (-p)*Complex.exp (Complex.I*p*(2*B))*reflectedFactor g B p -
      crestConnection g B p p*Complex.exp (Complex.I*(-p)*(2*B))*reflectedFactor g B (-p) := by
  have w : wallArgument B (2*B)=wallArgument (-B) 0 := by unfold wallArgument; ring_nf
  convert two_wave_connection hg hp B 0 using 1
  simp only [sub_zero,rightJost,w,reflectedFactor,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end ABCFormal.PoschlSeries
