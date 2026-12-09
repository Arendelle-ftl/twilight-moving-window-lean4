import ABCFormal.PoschlSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Differential equation for the convergent outgoing Gauss series on
the punctured unit disk. Using the Euler derivative w d/dw avoids any
formal division at the endpoints of the physical half-line. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set
open scoped Topology

def term (j : ℕ) (g : ℝ) (p w : ℂ) (n : ℕ) : ℂ :=
  (n:ℂ)^j * coeff g p n * w^n

def moment (j : ℕ) (g : ℝ) (p w : ℂ) : ℂ := ∑' n : ℕ, term j g p w n

@[simp] theorem moment_zero (g : ℝ) (p w : ℂ) : moment 0 g p w = profile g p w := by
  simp [moment, term, profile]

private theorem weighted_geo (j : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n:ℝ)^j*r^n) := by
  exact_mod_cast summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) j
    (r:=r) (by simpa [Real.norm_eq_abs,abs_of_nonneg hr])

theorem terms_summable {g : ℝ} (hg : 0 ≤ g) {p w : ℂ} (hp : ‖p‖ ≤ 1/2)
    (hw : ‖w‖ < 1) (j : ℕ) : Summable (term j g p w) := by
  obtain ⟨M,hM⟩ := major_bounded hg
  apply Summable.of_norm_bounded ((weighted_geo j (norm_nonneg _) hw).mul_right M)
  intro n
  simp only [term,norm_mul,norm_pow,Complex.norm_natCast]
  have h := mul_le_mul_of_nonneg_left ((coeff_bound hg hp n).trans (hM _)) (pow_nonneg (Nat.cast_nonneg n) j)
  simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg w) n)

theorem moment_derivative {g : ℝ} (hg : 0 ≤ g) {p w : ℂ} (hp : ‖p‖ ≤ 1/2)
    (hw : ‖w‖ < 1) (hw0 : w ≠ 0) (j : ℕ) :
    HasDerivAt (moment j g p) (moment (j+1) g p w / w) w := by
  obtain ⟨M,hM⟩ := major_bounded hg
  have hMn : 0 ≤ M := (norm_nonneg (coeff g p 0)).trans ((coeff_bound hg hp 0).trans (hM 0))
  obtain ⟨r,hwr,hr⟩ := exists_between hw
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hwr
  let der := fun n : ℕ => fun z : ℂ => ((n:ℂ)^j * coeff g p n) * ((n:ℂ)*z^(n-1))
  have derivs (n : ℕ) (z : ℂ) : HasDerivAt (fun y => term j g p y n) (der n z) z := by
    simpa only [term,der] using (hasDerivAt_pow n z).const_mul ((n:ℂ)^j * coeff g p n)
  have bounds (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball 0 r) :
      ‖der n z‖ ≤ ((n:ℝ)^(j+1) * r^n) * (M/r) := by
    have hz' : ‖z‖ ≤ r := (by simpa [dist_zero_right] using hz : ‖z‖ < r).le
    cases n with
    | zero => simp [der]
    | succ n =>
      simp only [der,norm_mul,norm_pow,Complex.norm_natCast,Nat.succ_sub_one]
      have h1 := (coeff_bound hg hp (n+1)).trans (hM _)
      have h2 := pow_le_pow_left₀ (norm_nonneg z) hz' n
      have h : ((n+1:ℕ):ℝ)^j * ‖coeff g p (n+1)‖ * (((n+1:ℕ):ℝ) * ‖z‖^n) ≤
          ((n+1:ℕ):ℝ)^j * M * (((n+1:ℕ):ℝ) * r^n) := by gcongr
      apply h.trans_eq
      rw [pow_succ r, pow_succ (((n+1:ℕ):ℝ)) j]
      field_simp
  have hn := hasDerivAt_tsum_of_isPreconnected
    (u:=fun n : ℕ => ((n:ℝ)^(j+1)*r^n)*(M/r)) (t:=Metric.ball 0 r)
    ((weighted_geo (j+1) hr0.le hr).mul_right (M/r))
    Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (fun n z _ => derivs n z)
    bounds (by simpa using hwr : w ∈ Metric.ball 0 r) (terms_summable hg hp hw j)
    (by simpa using hwr : w ∈ Metric.ball 0 r)
  convert hn using 1
  · rfl
  unfold moment
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  cases n with
  | zero => simp [term,der]
  | succ n =>
    simp only [term,der,Nat.succ_sub_one]
    rw [pow_succ w, pow_succ (((n+1:ℕ):ℂ)) j]
    field_simp

/-- Hypergeometric equation, written in Euler derivatives.
The recurrence is (n+1)(n+1-ip)c_(n+1)=(n(n+1)+g)c_n. -/
theorem euler_equation {g : ℝ} (hg : 0 ≤ g) {p w : ℂ} (hp : ‖p‖ ≤ 1/2)
    (hw : ‖w‖ < 1) :
    moment 2 g p w - Complex.I*p*moment 1 g p w =
      w*(moment 2 g p w + moment 1 g p w + g*profile g p w) := by
  have h0 := terms_summable hg hp hw 0
  have h1 := terms_summable hg hp hw 1
  have h2 := terms_summable hg hp hw 2
  rw [← moment_zero g p w]
  unfold moment
  rw [← tsum_mul_left, ← h2.tsum_sub (h1.mul_left _)]
  have hleft := h2.sub (h1.mul_left (Complex.I*p))
  rw [hleft.tsum_eq_zero_add]
  have h00 : term 2 g p w 0 - Complex.I*p*term 1 g p w 0 = 0 := by simp [term]
  rw [h00, zero_add]
  rw [← tsum_mul_left, ← h2.tsum_add h1, ← (h2.add h1).tsum_add (h0.mul_left _), ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)
  have hd : (n:ℂ)+1-Complex.I*p ≠ 0 := by
    intro h
    have heq : (n:ℂ)+1 = Complex.I*p := sub_eq_zero.mp h
    have he := congrArg norm heq
    have hn' : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by norm_cast
    rw [hn', norm_mul,Complex.norm_I,one_mul] at he
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  simp only [term, coeff, Nat.cast_succ,pow_succ w n, numerator]
  push_cast
  field_simp

end ABCFormal.PoschlSeries
