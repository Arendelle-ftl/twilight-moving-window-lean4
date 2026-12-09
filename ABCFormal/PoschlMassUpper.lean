import ABCFormal.PoschlExterior
import ABCFormal.PoschlCavity

/-! Upper exponential rate of the outgoing pole mass at a receding
Pöschl–Teller barrier. The Gauss coefficient comparison below retains the
correct exponent πq, uniformly throughout the interior mass interval. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set MeasureTheory
open scoped Topology

/-- Varying the momentum in the threshold disk costs at most n+1 at
coefficient n of the zero-energy hypergeometric series. -/
theorem coeff_zero_comparison {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) (n : ℕ) :
    ‖coeff g p n‖ ≤ ((n:ℝ)+1)*realCoeff g n := by
  apply (coeff_bound hg hp n).trans
  induction n with
  | zero => simp [major,realCoeff]
  | succ n ih =>
    have hn : 0 ≤ numerator g n := by unfold numerator; positivity
    have h1 : 0 < (n:ℝ)+1 := by positivity
    have h2 : 0 < (n:ℝ)+1/2 := by positivity
    have h3 : ((n:ℝ)+1)/(((n:ℝ)+1)*((n:ℝ)+1/2)) ≤ ((n:ℝ)+2)/((n:ℝ)+1)^2 := by
      rw [div_le_div_iff₀ (mul_pos h1 h2) (sq_pos_of_pos h1)]
      nlinarith [sq_nonneg (n:ℝ)]
    simp only [major,realCoeff,Nat.cast_succ]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih hn) (mul_pos h1 h2).le)
    convert mul_le_mul_of_nonneg_left h3 (mul_nonneg (realCoeff_nonneg hg n) hn) using 1 <;> ring

theorem coeff_cap {q : ℝ} (hq : 1 ≤ q) {p : ℂ} (hp : ‖p‖ ≤ 1/2) (n : ℕ) :
    ‖coeff (q^2) p n‖ ≤ (1+2*q^2)*Real.exp (Real.pi*q) := by
  have h₀ : 0 < q := by linarith
  have hπ : 1 ≤ Real.pi*q := one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) hq
  have he : 1 ≤ Real.exp (Real.pi*q) := Real.one_le_exp (by linarith)
  apply (coeff_zero_comparison (sq_nonneg q) hp n).trans
  cases n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,realCoeff,mul_one]
    exact he.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [sq_nonneg q]))
  | succ n =>
    have hcut := (scaledCoeff_bounds q n).2.trans (mul_le_mul_of_nonneg_left
      ((eulerProduct_mono q).ge_of_tendsto (eulerProduct_tendsto h₀) n) (sq_nonneg q))
    have hs : Real.sinh (Real.pi*q) / (Real.pi*q) ≤ Real.exp (Real.pi*q) := by
      apply (div_le_iff₀ (mul_pos Real.pi_pos h₀)).2
      apply le_trans (b:=Real.exp (Real.pi*q))
      · rw [Real.sinh_eq]; linarith [Real.exp_pos (-(Real.pi*q)), Real.exp_pos (Real.pi*q)]
      · exact le_mul_of_one_le_right (Real.exp_pos _).le hπ
    have hh := hcut.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg q))
    have hrec := realCoeff_nonneg (sq_nonneg q) (n+1)
    have hx := mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) hrec
    push_cast
    nlinarith [Real.exp_pos (Real.pi*q)]

/-- Real position profile with any momentum in the threshold disk. -/
theorem profile_mass_bound {q B x : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x) {p : ℂ} (hp : ‖p‖ ≤ 1/2) :
    ‖profile (q^2) p (wallArgument B x)‖ ≤
      (1+2*q^2)*Real.exp (Real.pi*q)*(1+Real.exp (2*B)) := by
  let w := wallArgument B 0
  let C := (1+2*q^2)*Real.exp (Real.pi*q)
  have hw := wallArgument_mem B 0
  have hW := wallArgument_mem B x
  have hn := fun n => coeff_cap hq hp n
  have hgeo := (hasSum_geometric_of_lt_one hw.1.le hw.2).mul_left C
  have h := tsum_of_norm_bounded hgeo (f:=fun n : ℕ => coeff (q^2) p n*(wallArgument B x:ℂ)^n)
    (fun n => by
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW.1]
      exact mul_le_mul (hn n) (pow_le_pow_left₀ hW.1.le ((wallArgument_strictAnti B).antitone hx) n)
        (pow_nonneg hW.1.le _) (by dsimp [C]; positivity))
  simpa only [wall_defect,one_div,inv_inv,C,profile] using h

def rawMass (q c : ℝ) (p : ℂ) : ℝ :=
  ∫ x in (0:ℝ)..outerRadius q (Real.log (c*q)),
    Complex.normSq (rightJost (q^2) (Real.log (c*q)) p x)

/-- An explicit polynomial prefactor suffices for the sharp upper action. -/
theorem rawMass_bound {q c : ℝ} (hq : 1 ≤ q) (hc : 0 < c) (hwall : 1 ≤ c*q)
    {p : ℂ} (hp : ‖p‖ ≤ 1/2) :
    rawMass q c p ≤ (c*(3*c*(1+c^2))^2)*q^17 * Real.exp (2*Real.pi*q) := by
  let B := Real.log (c*q)
  let R := outerRadius q B
  have hq₀ : 0 < q := by linarith
  have hR₀ : 0 ≤ R := add_nonneg (Real.log_nonneg hwall) (mul_nonneg (by norm_num) (Real.log_nonneg hq))
  have hR : Real.exp R = c*q^3 := by
    dsimp [R,outerRadius,B]
    rw [Real.exp_add,Real.exp_log (mul_pos hc hq₀),
      show 2*Real.log q = Real.log (q^2) by rw [Real.log_pow]; norm_num, Real.exp_log (sq_pos_of_pos hq₀)]
    ring
  have hR' : R ≤ c*q^3 := by rw [← hR]; linarith [Real.add_one_le_exp R]
  have hB : Real.exp (2*B) = (c*q)^2 := by
    rw [show 2*B=Real.log ((c*q)^2) by unfold B; rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  have hq2 : 1 ≤ q^2 := one_le_pow₀ hq
  let Z := (3*c*(1+c^2))*q^7*Real.exp (Real.pi*q)
  have hZ : ∀ x ∈ Icc 0 R, ‖rightJost (q^2) B p x‖ ≤ Z := by
    intro x hx
    have him : -(p.im) ≤ 1 := (neg_le_abs _).trans ((Complex.abs_im_le_norm p).trans (hp.trans (by norm_num)))
    have hph : ‖Complex.exp (Complex.I*p*x)‖ ≤ c*q^3 := by
      rw [← hR, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,one_mul,mul_zero,sub_zero,zero_sub]
      exact (mul_le_of_le_one_left hx.1 him).trans hx.2
    rw [rightJost,norm_mul]
    have hprof := profile_mass_bound (B:=B) hq hx.1 hp
    rw [hB] at hprof
    calc
      _ ≤ (c*q^3)*((1+2*q^2)*Real.exp (Real.pi*q)*(1+(c*q)^2)) :=
        mul_le_mul hph hprof (norm_nonneg _) (by positivity)
      _ ≤ (c*q^3)*((3*q^2)*Real.exp (Real.pi*q)*((1+c^2)*q^2)) := by
        gcongr <;> nlinarith [sq_nonneg c]
      _ = Z := by dsimp [Z]; ring
  have hind := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=R)
    (f:=fun x : ℝ => Complex.normSq (rightJost (q^2) B p x)) (C:=Z^2) (fun x hx => by
      have hm : x ∈ Icc 0 R := by simpa only [uIcc_of_le hR₀] using (uIoc_subset_uIcc hx)
      rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hZ x hm) 2)
  rw [sub_zero,abs_of_nonneg hR₀] at hind
  have hraw : rawMass q c p ≤ ‖rawMass q c p‖ := by simpa only [Real.norm_eq_abs] using le_abs_self _
  calc
    _ ≤ Z^2*R := hraw.trans hind
    _ ≤ Z^2*(c*q^3) := mul_le_mul_of_nonneg_left hR' (sq_nonneg _)
    _ = _ := by
      dsimp [Z]
      rw [show 2*Real.pi*q = Real.pi*q+Real.pi*q by ring, Real.exp_add]
      ring

/-- Upper action in the epsilon formulation of the limsup, also valid for
any wandering complex momentum in the closed low-energy disk. -/
theorem raw_mass_upper_action {c : ℝ} (hc : 0 < c) {p : ℝ → ℂ}
    (hp : ∀ᶠ q : ℝ in atTop, ‖p q‖ ≤ 1/2) :
    ∀ r : ℝ, 2 < r → ∀ᶠ q : ℝ in atTop, Real.log (rawMass q c (p q))/(Real.pi*q) < r := by
  let C := c*(3*c*(1+c^2))^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hS : Tendsto (fun q : ℝ => Real.pi*q) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
  have hlog : Tendsto (fun q : ℝ => Real.log q/q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have H := ((tendsto_const_nhds (x:=Real.log C)).div_atTop hS).add ((hlog.const_mul (17/Real.pi)).add_const 2)
  simp only [mul_zero,zero_add] at H
  intro r hr
  filter_upwards [H.eventually (gt_mem_nhds hr),hp,eventually_ge_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop hc).eventually_ge_atTop 1] with q hh hpq hq hwall
  have hq₀ : 0 < q := by linarith
  have hR : 0 ≤ outerRadius q (Real.log (c*q)) :=
    add_nonneg (Real.log_nonneg hwall) (mul_nonneg (by norm_num) (Real.log_nonneg hq))
  have hm : 0 ≤ rawMass q c (p q) := intervalIntegral.integral_nonneg hR (fun _ _ => Complex.normSq_nonneg _)
  rcases eq_or_lt_of_le hm with hz|hpos
  · rw [← hz, Real.log_zero,zero_div]; linarith
  have hcap := Real.log_le_log hpos (rawMass_bound hq hc hwall hpq)
  change Real.log (rawMass q c (p q)) ≤ Real.log (C*q^17*Real.exp (2*Real.pi*q)) at hcap
  rw [Real.log_mul (mul_pos hC (pow_pos hq₀ _)).ne' (Real.exp_ne_zero _),Real.log_exp,
    Real.log_mul hC.ne' (pow_pos hq₀ _).ne',Real.log_pow] at hcap
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right hcap (mul_pos Real.pi_pos hq₀).le)
  convert hh using 1
  change (_+_+_)/(Real.pi*q) = _
  field_simp [Real.pi_ne_zero,hq₀.ne']
  ring

end ABCFormal.PoschlSeries
