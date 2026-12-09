import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! ## Classical forbidden action of the translated Pöschl–Teller barrier
At energy p², 0<p<q, both turning points delimit a finite forbidden interval.
In the Dirichlet half-line application this entire interval must lie to the right
of the wall. All variables are in the dimensionless units of Appendix C. -/

noncomputable section
namespace ABCFormal.PoschlTeller
open Real Set Filter Topology MeasureTheory

def potential (q B x : ℝ) : ℝ := (q / cosh (x - B)) ^ 2

theorem continuous_potential (q B : ℝ) : Continuous (potential q B) :=
  (continuous_const.div (Real.continuous_cosh.comp
    (continuous_id.sub continuous_const)) (fun _ => (Real.cosh_pos _).ne')).pow 2

/-- An antiderivative with finite, continuous limits at both turning points. -/
private def primitive (p r x : ℝ) : ℝ :=
  (p * cosh r) * arcsin (cosh r * sinh x / (sinh r * cosh x)) -
    p * arcsin (sinh x / sinh r)

private theorem sqrt_ratio {b c s a D : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hD : 0 < D)
    (hds : D ^ 2 = a ^ 2 - s ^ 2)
    (hid : a ^ 2 * c ^ 2 - b ^ 2 * s ^ 2 = a ^ 2 - s ^ 2) :
    sqrt (1 - (s / a)^2) = D/a ∧
    sqrt (1 - (b*s/(a*c))^2) = D/(a*c) := by
  constructor
  · apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos hD ha)).2
    field_simp
    nlinarith
  · apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos hD (mul_pos ha hc))).2
    field_simp
    nlinarith

set_option maxHeartbeats 1500000 in
private theorem primitive_deriv {p r x : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hx : x ∈ Ioo (-r) r) :
    HasDerivAt (primitive p r) (sqrt ((p * cosh r / cosh x)^2-p^2)) x := by
  let D := sqrt (sinh r ^ 2 - sinh x ^ 2)
  have ha : 0 < sinh r := sinh_pos_iff.mpr hr
  have hc := cosh_pos x
  have hb := cosh_pos r
  have hsu := sinh_lt_sinh.mpr hx.2
  have hsl : -sinh r < sinh x := by simpa using sinh_lt_sinh.mpr hx.1
  have hds : 0 < sinh r ^ 2 - sinh x ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hsu) (show 0 < sinh r + sinh x by linarith)]
  have hd : 0 < D := Real.sqrt_pos.mpr hds
  have hd2 : D^2 = sinh r ^ 2 - sinh x ^ 2 := Real.sq_sqrt hds.le
  have hrid := Real.cosh_sq_sub_sinh_sq r
  have hxid := Real.cosh_sq_sub_sinh_sq x
  have hcross : sinh r^2 * cosh x^2 - cosh r^2 * sinh x^2 = sinh r^2 - sinh x^2 := by
    linear_combination (sinh r)^2 * hxid - (sinh x)^2 * hrid
  obtain ⟨h1,h2⟩ := sqrt_ratio ha hc hd hd2 hcross
  have hn {t : ℝ} (ht : 0 < sqrt (1-t^2)) : t ≠ -1 ∧ t ≠ 1 := by
    have ht' := Real.sqrt_pos.mp ht
    constructor <;> rintro rfl <;> norm_num at ht'
  obtain ⟨h11,h12⟩ := hn (h1.symm ▸ div_pos hd ha)
  obtain ⟨h21,h22⟩ := hn (h2.symm ▸ div_pos hd (mul_pos ha hc))
  have hright := ((Real.hasDerivAt_arcsin h11 h12).comp x
    ((Real.hasDerivAt_sinh x).div_const (sinh r))).const_mul p
  have hum := (Real.hasDerivAt_sinh x).const_mul (cosh r)
  have hden := (Real.hasDerivAt_cosh x).const_mul (sinh r)
  have hleft := ((Real.hasDerivAt_arcsin h21 h22).comp x
    (hum.div hden (mul_pos ha hc).ne')).const_mul (p * cosh r)
  have hcd : cosh r^2 - cosh x^2 = D^2 := by linarith
  have hsqrt : sqrt ((p * cosh r / cosh x)^2-p^2) = p*D/cosh x := by
    rw [show (p * cosh r / cosh x)^2-p^2 =
      p^2 * (cosh r^2 - cosh x^2) / cosh x^2 by
        field_simp [hc.ne'], hcd, ← mul_pow, ← div_pow]
    exact Real.sqrt_sq (by positivity)
  have hrhs : (cosh r * cosh x * (sinh r * cosh x) -
      cosh r * sinh x * (sinh r * sinh x)) / (sinh r * cosh x)^2 =
      cosh r / (sinh r * cosh x^2) := by
    rw [show cosh r * cosh x * (sinh r * cosh x) -
      cosh r * sinh x * (sinh r * sinh x) =
      cosh r * sinh r * (cosh x^2 - sinh x^2) by ring, hxid]
    field_simp [ha.ne',hc.ne']
  convert hleft.sub hright using 1
  · funext y
    rfl
  rw [hsqrt, h1, h2, hrhs,
    show 1/(D/(sinh r*cosh x))*(cosh r/(sinh r*cosh x^2)) = cosh r/(D*cosh x)
      by field_simp [ha.ne',hc.ne',hd.ne'],
    show 1/(D/sinh r)*(cosh x/sinh r) = cosh x/D
      by field_simp [ha.ne',hd.ne'] ]
  calc p*D/cosh x = p*D^2/(D*cosh x) := by field_simp [hd.ne',hc.ne']
       _ = _ := by rw [← hcd]; field_simp [hd.ne',hc.ne']

private theorem primitive_action {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    (∫ x in (-r)..r, sqrt ((p * cosh r / cosh x)^2 - p^2)) =
      π * (p * cosh r - p) := by
  have ha := (sinh_pos_iff.mpr hr).ne'
  have hpc : Continuous (primitive p r) := by
    unfold primitive
    fun_prop (disch := first | exact ha | exact fun x => mul_ne_zero ha (cosh_pos x).ne' | positivity)
  have hic : Continuous (fun x : ℝ => sqrt ((p * cosh r / cosh x)^2-p^2)) := by
    fun_prop (disch := first | exact fun x => (cosh_pos x).ne' | positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show -r ≤ r by linarith) hpc.continuousOn (fun _ hx => primitive_deriv hp hr hx)
    (hic.intervalIntegrable ..)]
  have hb := (cosh_pos r).ne'
  simp only [primitive, sinh_neg, cosh_neg]
  rw [show cosh r * sinh r / (sinh r * cosh r) = 1 by field_simp,
    show cosh r * -sinh r / (sinh r * cosh r) = -1 by field_simp,
    div_self ha, neg_div, div_self ha, arcsin_neg, arcsin_one]
  ring

/-- Positive half-width of the forbidden interval. -/
def turningRadius (q p : ℝ) : ℝ := arsinh (sqrt ((q/p)^2-1))

theorem turningRadius_spec {q p : ℝ} (hp : 0 < p) (hq : p < q) :
    0 < turningRadius q p ∧ cosh (turningRadius q p) = q/p := by
  have h : 1 < q/p := (one_lt_div hp).2 hq
  have h' : 0 < (q/p)^2-1 := by nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) h]
  constructor
  · exact arsinh_pos_iff.mpr (sqrt_pos.mpr h')
  · simp only [turningRadius, cosh_arsinh, Real.sq_sqrt h'.le]
    rw [show 1 + ((q/p)^2 - 1) = (q/p)^2 by ring, Real.sqrt_sq (by linarith)]

theorem action_exact {q p : ℝ} (B : ℝ) (hp : 0 < p) (hq : p < q) :
    (∫ x in (B - turningRadius q p)..(B + turningRadius q p),
      sqrt (potential q B x - p^2)) = π * (q-p) := by
  let r := turningRadius q p
  obtain ⟨hr,hcosh⟩ := turningRadius_spec hp hq
  have hq' : p * cosh r = q := by dsimp [r]; rw [hcosh]; field_simp
  change (∫ x in (B-r)..(B+r), (fun y => sqrt ((q/cosh y)^2 - p^2)) (x-B)) = _
  rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ => sqrt ((q/cosh y)^2 - p^2)) B]
  rw [show B-r-B = -r by ring, show B+r-B = r by ring]
  simpa only [hq'] using primitive_action (p := p) (r := r) hp hr

end ABCFormal.PoschlTeller
