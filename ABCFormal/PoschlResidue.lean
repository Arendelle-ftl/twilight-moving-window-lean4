import ABCFormal.PoschlPrepared
import ABCFormal.PoschlPair
import ABCFormal.PoschlSlopeHolomorphic

/-! Bilinear finite-interval normalization and energy residue of a simple
outgoing Dirichlet pole. The moving upper endpoint contributes a spatial
Wronskian involving energy derivatives of the outgoing solution. -/

noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter MeasureTheory Complex
open scoped Topology

/-- The signed residue convention uses (p²-k²)G(k). -/
def poleFactor (g B : ℝ) (p : ℂ) :=
  -(2*p)*rightJostSlope g B p 0/deriv (fun k => rightJost g B k 0) p

/-- An arbitrary continuous numerator divided by the actual wall Jost
function at a simple Dirichlet pole. -/
theorem residue_numerator {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ < 1/2) (B : ℝ)
    (hz : rightJost g B p 0 = 0) (hd : deriv (fun k => rightJost g B k 0) p ≠ 0)
    {N : ℂ → ℂ} (hN : ContinuousAt N p) :
    Tendsto (fun k : ℂ => (p^2-k^2)*(N k/rightJost g B k 0)) (𝓝[≠] p)
      (𝓝 (-(2*p)*N p / deriv (fun k => rightJost g B k 0) p)) := by
  have hden := hasDerivAt_iff_tendsto_slope.mp (rightJost_analytic_at hg B 0 hp).differentiableAt.hasDerivAt
  have hnum := ((((continuousAt_const (y:=p)).add (continuousAt_id (x:=p))).neg.mul hN).continuousWithinAt (s:={p}ᶜ)).tendsto
  have H := hnum.div hden hd
  simp only [Pi.mul_apply,Pi.neg_apply,Pi.add_apply,id_eq,← two_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hkp : k-p ≠ 0 := sub_ne_zero.mpr hk
  simp only [slope_def_field,hz,sub_zero,Pi.div_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply,id_eq]
  by_cases hz' : rightJost g B k 0 = 0
  · simp [hz']
  field_simp
  ring

def pairGreen (g B : ℝ) (k : ℂ) (x y : ℝ) :=
  pairRegular g B k (min x y) * rightJost g B k (max x y)/rightJost g B k 0

end ABCFormal.PoschlSeries
