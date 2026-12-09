import ABCFormal.PoschlCauchyCore
import ABCFormal.PoschlSlopeHolomorphic

/-! Cauchy bounds on compact momentum disks, at the same exponential scale
as the wall solutions and with explicit fourth-degree polynomial growth. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex
open scoped Topology

theorem wallValue_analytic (q c : ℝ) {z : ℂ} (hz : ‖z‖<1/2) :
    AnalyticAt ℂ (wallValue q c) z := rightJost_analytic_at (sq_nonneg q) (Real.log (c*q)) 0 hz

theorem wallSlope_analytic (q c : ℝ) {z : ℂ} (hz : ‖z‖<1/2) :
    AnalyticAt ℂ (wallSlope q c) z := rightJostSlope_analytic_at (sq_nonneg q) (Real.log (c*q)) 0 hz

theorem wall_cauchy_bundle {c r : ℝ} (hc : 0<c) (hr : r<1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ q : ℝ, 1≤q → ∀ p : ℂ, ‖p‖≤r →
      let U := C*q^4*Real.exp (Real.pi*q)
      ‖wallValue q c p‖≤U ∧ ‖wallSlope q c p‖≤U ∧ ‖deriv (wallValue q c) p‖≤U ∧
        ‖deriv (wallSlope q c) p‖≤U ∧ ‖deriv (deriv (wallValue q c)) p‖≤U := by
  let K := 9*(1+c^2)
  let d := (1/2-r)/3
  have hd : 0<d := by dsimp [d]; linarith
  have hk : 0<K := by dsimp [K]; positivity
  have h1 : r+d<1/2 := by dsimp [d]; linarith
  have h2 : (r+d)+d<1/2 := by dsimp [d]; linarith
  refine ⟨K+K/d+K/d/d,by positivity,?_⟩
  intro q hq p hp
  let W := q^4*Real.exp (Real.pi*q)
  have hW : 0≤W := by dsimp [W]; positivity
  have hb {z : ℂ} (hz : ‖z‖≤1/2) : ‖wallValue q c z‖≤K*W ∧ ‖wallSlope q c z‖≤K*W := by
    simpa only [K,W,mul_assoc] using wall_cauchy_data_bound hq hc hz
  have hf1 {z : ℂ} (hz : ‖z‖≤r+d) : ‖deriv (wallValue q c) z‖≤K*W/d :=
    disk_cauchy hd h2 (fun t ht => wallValue_analytic q c ht)
      (fun _ ht => (hb (ht.trans h2.le)).1) hz
  have hF := hf1 (hp.trans (by linarith))
  have hD := disk_cauchy hd h1 (fun t ht => wallSlope_analytic q c ht)
    (fun _ ht => (hb (ht.trans h1.le)).2) hp
  have hFF := disk_cauchy hd h1 (fun t ht => (wallValue_analytic q c ht).deriv) (fun _ ht => hf1 ht) hp
  have h0 : K≤K+K/d+K/d/d := by linarith [div_nonneg hk.le hd.le,div_nonneg (div_nonneg hk.le hd.le) hd.le]
  have hc1 : K/d≤K+K/d+K/d/d := by linarith [div_nonneg (div_nonneg hk.le hd.le) hd.le]
  have hc2 : K/d/d≤K+K/d+K/d/d := by linarith [div_nonneg hk.le hd.le]
  have hMain : (K+K/d+K/d/d)*W = (K+K/d+K/d/d)*q^4*Real.exp (Real.pi*q) := by dsimp [W]; ring
  have s0 := (mul_le_mul_of_nonneg_right h0 hW).trans_eq hMain
  have s1 := (mul_le_mul_of_nonneg_right hc1 hW).trans_eq hMain
  have s2 := (mul_le_mul_of_nonneg_right hc2 hW).trans_eq hMain
  rw [show K/d*W=K*W/d by ring] at s1
  rw [show K/d/d*W=K*W/d/d by ring] at s2
  exact ⟨(hb (hp.trans hr.le)).1.trans s0,(hb (hp.trans hr.le)).2.trans s0,hF.trans s1,hD.trans s1,hFF.trans s2⟩

end ABCFormal.PoschlSeries
