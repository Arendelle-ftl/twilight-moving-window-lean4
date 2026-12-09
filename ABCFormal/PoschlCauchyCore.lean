import ABCFormal.PoschlMassUpper
import ABCFormal.PoschlFourier
import Mathlib.Analysis.Complex.Liouville

/-! Sharp exponential upper bounds for spatial Cauchy data at the wall.
The factor (1-w) in the derivative removes one order of growth of the moment. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Complex
open scoped Topology

def wallValue (q c : ℝ) (p : ℂ) : ℂ := rightJost (q^2) (Real.log (c*q)) p 0
def wallSlope (q c : ℝ) (p : ℂ) : ℂ := rightJostSlope (q^2) (Real.log (c*q)) p 0

theorem wall_cauchy_data_bound {q c : ℝ} (hq : 1 ≤ q) (hc : 0<c)
    {p : ℂ} (hp : ‖p‖≤1/2) :
    ‖wallValue q c p‖ ≤ 9*(1+c^2)*q^4*Real.exp (Real.pi*q) ∧
    ‖wallSlope q c p‖ ≤ 9*(1+c^2)*q^4*Real.exp (Real.pi*q) := by
  let B := Real.log (c*q)
  let w := wallArgument B 0
  let H := (1+2*q^2)*Real.exp (Real.pi*q)
  have hw := wallArgument_mem B 0
  have hw' : 0<w ∧ w<1 := hw
  have hdef : 1-w=1/(1+(c*q)^2) := by
    dsimp only [w]
    rw [wall_defect,show 2*B=Real.log ((c*q)^2) by dsimp [B]; rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have hH : 0≤H := by dsimp [H]; positivity
  have hb : ‖profile (q^2) p w‖ ≤ H/(1-w) := by
    have hx := profile_mass_bound (B:=B) hq (by norm_num : (0:ℝ)≤0) hp
    rw [wall_defect] 
    simpa only [one_div,div_inv_eq_mul, H] using hx
  have hg := (hasSum_coe_mul_geometric_of_norm_lt_one (r:=w)
    (show ‖w‖<1 by rw [Real.norm_eq_abs,abs_of_pos hw'.1]; exact hw'.2)).mul_left H
  have hmoment : ‖moment 1 (q^2) p w‖ ≤ H*(w/(1-w)^2) := by
    apply tsum_of_norm_bounded hg
    intro n
    simp only [term,norm_mul,norm_pow,pow_one,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw'.1]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coeff_cap hq hp n)
      (Nat.cast_nonneg n)) (pow_nonneg hw'.1.le n)
    exact h.trans_eq (by dsimp [H]; ring)
  have hpw : ‖wallValue q c p‖ = ‖profile (q^2) p w‖ := by simp [wallValue,rightJost,B,w]
  have hsw : wallSlope q c p = I*p*profile (q^2) p w + (2*((w:ℂ)-1))*moment 1 (q^2) p w := by
    change exp (I*p*(0:ℝ))*(I*p*moment 0 _ _ _+(2*((w:ℂ)-1))*moment 1 _ _ _) = _
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,moment_zero]
    rfl
  have hd : 0<1-w := sub_pos.mpr hw'.2
  have hfac : ‖(2:ℂ)*((w:ℂ)-1)‖=2*(1-w) := by
    rw [norm_mul,Complex.norm_ofNat,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hw'.2.le)]
    ring
  have hwall : ‖wallSlope q c p‖ ≤ 3*(H/(1-w)) := by
    rw [hsw]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul I p,Complex.norm_I,one_mul,norm_mul,hfac]
    calc
      _ ≤ (1/2)*(H/(1-w)) + (2*(1-w))*(H*(w/(1-w)^2)) :=
        add_le_add (mul_le_mul hp hb (norm_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left hmoment (by positivity))
      _ ≤ _ := by
        have hstep : (2*(1-w))*(H*(w/(1-w)^2)) = (2*w)*(H/(1-w)) := by field_simp [hd.ne']
        rw [hstep]
        have H0 : 0≤H/(1-w) := div_nonneg hH hd.le
        nlinarith only [mul_le_mul_of_nonneg_right hw'.2.le H0,H0]
  have hpoly : 3*(H/(1-w)) ≤ 9*(1+c^2)*q^4*Real.exp (Real.pi*q) := by
    rw [hdef,one_div,div_inv_eq_mul]
    have hq2 : 1≤q^2 := one_le_pow₀ hq
    have h1 : 1+2*q^2≤3*q^2 := by linarith
    have h2 : 1+(c*q)^2 ≤ (1+c^2)*q^2 := by rw [mul_pow]; linarith
    have h := mul_le_mul h1 h2 (by positivity) (by positivity)
    dsimp [H]
    nlinarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos (Real.pi*q)).le]
  exact ⟨(hpw ▸ hb).trans (le_trans (le_mul_of_one_le_left (div_nonneg hH hd.le) (by norm_num : (1:ℝ)≤3)) hpoly),hwall.trans hpoly⟩

/-- Move one derivative inward by a margin d. -/
theorem disk_cauchy {F : ℂ → ℂ} {r d t M : ℝ} (hd : 0<d) (hr : r+d<t)
    (hF : ∀ z : ℂ, ‖z‖<t → AnalyticAt ℂ F z)
    (hb : ∀ z : ℂ, ‖z‖≤r+d → ‖F z‖≤M) {p : ℂ} (hp : ‖p‖≤r) :
    ‖deriv F p‖≤M/d := by
  have hcl {z : ℂ} (hz : z ∈ Metric.closedBall p d) : ‖z‖≤r+d := by
    have h := norm_sub_norm_le z p
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    linarith
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball p hd.ne']
    exact fun z hz => (hF z ((hcl hz).trans_lt hr)).differentiableAt.differentiableWithinAt
  · intro z hz
    exact hb z (hcl (Metric.sphere_subset_closedBall hz))

end ABCFormal.PoschlSeries
