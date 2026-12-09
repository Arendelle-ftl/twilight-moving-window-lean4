import ABCFormal.PoschlMassUpper
import ABCFormal.PoschlCrest

/-! Forbidden-region geometry for the inward coordinate u=B-x. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Real
open scoped Topology

def launchScale : ℝ := Real.sqrt (1/8)
def inwardLaunch (q : ℝ) : ℝ := -Real.log (q / launchScale)
def inwardWave (q B : ℝ) (p : ℂ) (u : ℝ) : ℂ := rightJost (q^2) B p (B-u)
def inwardSlope (q B : ℝ) (p : ℂ) (u : ℝ) : ℂ := -rightJostSlope (q^2) B p (B-u)
def inwardV (q u : ℝ) : ℝ := q^2/Real.cosh u ^2
def subMomentum (ε q u : ℝ) : ℝ := (1-ε)*q/Real.cosh u
def subMomentumD (ε q u : ℝ) : ℝ := -(1-ε)*q*Real.sinh u/(Real.cosh u)^2
def subPrimitive (ε q u : ℝ) : ℝ := (1-ε)*q*Real.arctan (Real.sinh u)

theorem inwardWave_deriv {q B : ℝ} {p : ℂ} (hp : ‖p‖≤1/2) (u : ℝ) :
    HasDerivAt (inwardWave q B p) (inwardSlope q B p u) u := by
  have h := (rightJost_hasDerivAt (sq_nonneg q) hp B (B-u)).scomp u
    ((hasDerivAt_const u B).sub (hasDerivAt_id u))
  change HasDerivAt (fun y => rightJost (q^2) B p (B-y)) _ u
  simpa [Function.comp_def,inwardSlope] using h

theorem inwardSlope_deriv {q B : ℝ} {p : ℂ} (hp : ‖p‖≤1/2) (u : ℝ) :
    HasDerivAt (inwardSlope q B p) ((((inwardV q u : ℝ):ℂ)-p^2)*inwardWave q B p u) u := by
  have h := ((rightJostSlope_hasDerivAt (sq_nonneg q) hp B (B-u)).scomp u
    ((hasDerivAt_const u B).sub (hasDerivAt_id u))).neg
  change HasDerivAt (fun y => -rightJostSlope (q^2) B p (B-y)) _ u
  simpa [Pi.neg_def,Function.comp_def,inwardWave,inwardV,sub_sub_cancel_left] using h

theorem subMomentum_deriv (ε q u : ℝ) :
    HasDerivAt (subMomentum ε q) (subMomentumD ε q u) u := by
  apply ((hasDerivAt_const u ((1-ε)*q)).div (Real.hasDerivAt_cosh u)
    (Real.cosh_pos u).ne').congr_deriv
  dsimp [subMomentumD]
  ring

theorem subPrimitive_deriv (ε q u : ℝ) :
    HasDerivAt (subPrimitive ε q) (subMomentum ε q u) u := by
  apply (((Real.hasDerivAt_arctan _).comp u (Real.hasDerivAt_sinh u)).const_mul ((1-ε)*q)).congr_deriv
  have h := Real.cosh_sq_sub_sinh_sq u
  dsimp [subMomentum]
  rw [show 1+Real.sinh u^2=Real.cosh u ^2 by linarith]
  field_simp [(Real.cosh_pos u).ne']

theorem subMomentum_slope {ε q : ℝ} (hε : ε<1) (hq : 0≤q) (u : ℝ) :
    0≤subMomentum ε q u ∧ -(subMomentum ε q u) ≤ subMomentumD ε q u := by
  have hx := Real.cosh_pos u
  have hr : Real.sinh u ≤ Real.cosh u := by
    rw [Real.cosh_eq,Real.sinh_eq]; linarith [Real.exp_pos (-u)]
  constructor
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hε.le) hq) hx.le
  · unfold subMomentum subMomentumD
    rw [neg_div',div_le_div_iff₀ hx (sq_pos_of_pos hx)]
    have H := mul_le_mul_of_nonneg_right hr (mul_nonneg (mul_nonneg (sub_nonneg.mpr hε.le) hq) hx.le)
    nlinarith only [H]

theorem launchScale_pos : 0<launchScale := Real.sqrt_pos.mpr (by norm_num)

theorem launch_log_atTop : Tendsto (fun q : ℝ => Real.log (q/launchScale)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const launchScale_pos)

private theorem launch_strength {q : ℝ} (hq : 1 ≤ q) :
    Real.cosh (inwardLaunch q) ≤ 2*q := by
  let a := launchScale
  have ha : 0<a := launchScale_pos
  have haa : a^2=1/8 := Real.sq_sqrt (by norm_num)
  have hal : 1/3≤a := by nlinarith
  have hau : a≤1 := by nlinarith
  have hq' : 0<q := by linarith
  have h1 : q/a ≤ 3*q := (div_le_iff₀ ha).mpr (by nlinarith [mul_le_mul_of_nonneg_right hal hq'.le])
  have h2 : a/q ≤ q := (div_le_iff₀ hq').mpr (by nlinarith [sq_nonneg (q-1)])
  rw [inwardLaunch,Real.cosh_neg,Real.cosh_log (div_pos hq' ha),inv_div]
  linarith

theorem eventually_forbidden_geometry {p : ℝ → ℂ} (hp : ∀ᶠ q in atTop, ‖p q‖≤1/2)
    {R ε : ℝ} (hR : 0≤R) (hε : 0<ε) (hε' : ε<1) :
    ∀ᶠ q : ℝ in atTop, inwardLaunch q ≤ -R ∧
      (∀ u ∈ Icc (inwardLaunch q) (R+2), 0≤ inwardV q u - ((p q)^2).re) ∧
      (∀ u ∈ Icc (-R) R, (subMomentum ε q u)^2≤ inwardV q u - ((p q)^2).re) := by
  have he : 0<1-(1-ε)^2 := by nlinarith [mul_pos hε (by linarith : 0<2-ε)]
  let M := Real.cosh R/Real.sqrt (1-(1-ε)^2)
  have hs := Real.sq_sqrt he.le
  filter_upwards [hp,eventually_ge_atTop (1:ℝ),launch_log_atTop.eventually_ge_atTop (R+2),
    eventually_ge_atTop M] with q hpq hq hl hqM
  have hq' : 0<q := by linarith
  have hp' : ((p q)^2).re ≤ 1/4 := by
    calc
      _ ≤ ‖(p q)^2‖ := Complex.re_le_norm _
      _ ≤ (1/2:ℝ)^2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hpq 2
      _ = _ := by norm_num
  change R+2≤Real.log (q/launchScale) at hl
  have hll : inwardLaunch q ≤ -(R+2) := by unfold inwardLaunch; linarith
  refine ⟨by linarith,?_,?_⟩
  · intro u hu
    have hcos : Real.cosh u ≤ 2*q := (Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonpos (by linarith : inwardLaunch q≤0),abs_le]
      constructor <;> linarith [hu.1,hu.2])).trans (launch_strength hq)
    have hh := mul_nonneg (sub_nonneg.mpr hcos) (show 0≤2*q+Real.cosh u by positivity)
    change 0≤q^2/Real.cosh u^2-_
    apply sub_nonneg.mpr (hp'.trans ((le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos u))).mpr ?_))
    nlinarith only [hh]
  · intro u hu
    have hcos : Real.cosh u ≤ Real.cosh R :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hR]; exact abs_le.mpr hu)
    have hM : Real.cosh R ≤ q*Real.sqrt (1-(1-ε)^2) := (div_le_iff₀ (Real.sqrt_pos.mpr he)).mp hqM
    have hs' := (sq_le_sq₀ (Real.cosh_pos u).le
      (mul_nonneg hq'.le (Real.sqrt_nonneg _))).2 (hcos.trans hM)
    rw [mul_pow,hs] at hs'
    have H := mul_le_mul_of_nonneg_right hp' (sq_nonneg (Real.cosh u))
    unfold subMomentum inwardV
    rw [div_pow,le_sub_iff_add_le,← le_sub_iff_add_le',← sub_div,
      le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos u))]
    nlinarith only [hs',H,sq_nonneg (Real.cosh u)]

end ABCFormal.PoschlSeries
