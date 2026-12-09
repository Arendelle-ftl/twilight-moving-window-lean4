import ABCFormal.MovingGreenBox
import ABCFormal.MovingGreenCap
import ABCFormal.ProfileWallExterior

/-! Normalization of the actual half-line Hilbert vectors used as initial
data in the unitary evolution. -/
noncomputable section
namespace ABCFormal.MovingGreen
open MeasureTheory Set Filter Complex Twilight ProfileModel ProfileBox ProfilePoleCap
open scoped Interval Topology

def boxedVector (B : Barrier) : HalfLineSpace :=
  (prepared_memLp B (boxInput_cont B.well_pos) (by norm_num : (0:ℝ)<1)).toLp _

def capVector (B : Barrier) (e h : ℝ→ℝ) (q : ℝ) (hh : 0<h q) : HalfLineSpace :=
  (prepared_memLp B (capInput_cont B e h q) hh).toLp _

/-- Ground branch of the cap family. The branch is physical for every
sufficiently large barrier height by the Robin shooting theorem. -/
def cappedVector (B : Barrier) (vc : ℝ) (k : ℝ→ℝ) (q : ℝ) : HalfLineSpace :=
  if hh : 0<rootH vc q (k q) then
    capVector B (fun r => (k r)^2) (fun r => rootH vc r (k r)) q hh
  else 0

theorem cappedVector_eq (B : Barrier) (vc : ℝ) (k : ℝ→ℝ) (q : ℝ) (hh : 0<rootH vc q (k q)) :
    cappedVector B vc k q=capVector B (fun r => (k r)^2) (fun r => rootH vc r (k r)) q hh := by
  simp [cappedVector,hh]

private theorem unit_of_mass {f : ℝ→ℂ} (hf : MemLp f 2 halfLineMeasure)
    (hm : (∫ x in Ioi (0:ℝ), ‖f x‖^2)=1) : ‖hf.toLp f‖=1 := by
  have hi : @inner ℂ HalfLineSpace _ (hf.toLp f) (hf.toLp f) =
      ((∫ x, ‖f x‖^2 ∂halfLineMeasure:ℝ):ℂ) := by
    rw [L2.inner_def,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx,RCLike.inner_apply']
    exact (Complex.normSq_eq_norm_sq (f x) ▸ Complex.normSq_eq_conj_mul_self).symm
  have H := norm_sq_eq_re_inner (𝕜:=ℂ) (hf.toLp f)
  rw [hi] at H
  change ‖hf.toLp f‖^2=(∫ x, ‖f x‖^2 ∂halfLineMeasure) at H
  change (∫ x, ‖f x‖^2 ∂halfLineMeasure)=1 at hm
  rw [hm] at H
  nlinarith [norm_nonneg (hf.toLp f)]

theorem prepared_box_eq (B : Barrier) (x : ℝ) :
    prepared B (boxInput B.a) 1 x=boxInput B.a x := by
  have hba := lt_add_of_pos_right B.a B.width_pos
  by_cases hx : B.a+B.d≤x
  · simp [prepared,ProfileTransfer.join,hx,boxInput,not_le_of_gt hba,not_le_of_gt (hba.trans_le hx)]
  · simp [prepared,ProfileTransfer.join,hx]

theorem boxedVector_norm (B : Barrier) : ‖boxedVector B‖=1 := by
  apply unit_of_mass
  simp_rw [prepared_box_eq]
  have H (x : ℝ) : ‖boxInput B.a x‖^2 = (Iic B.a).indicator (fun y => box B.a y^2) x := by
    by_cases hx : x≤B.a
    · simp [boxInput,hx,Real.norm_eq_abs]
    · simp [boxInput,hx]
  simp_rw [H]
  rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,←intervalIntegral.integral_of_le B.well_pos.le]
  exact box_normalized B.well_pos

theorem capVector_norm (B : Barrier) (e h : ℝ→ℝ) (q : ℝ) (hh : 0<h q)
    (hx : (B.regular q).y (e q) (B.a+B.d)≠0) : ‖capVector B e h q hh‖=1 := by
  apply unit_of_mass
  simp_rw [prepared_cap_eq]
  exact B.capState_unit_mass e h q hh hx

theorem cappedVector_norm (B : Barrier) {vc : ℝ} {k : ℝ→ℝ} (g : B.CappedGround vc k) :
    ∀ᶠ q : ℝ in atTop, ‖cappedVector B vc k q‖=1 := by
  filter_upwards [g.mode] with q hq
  rw [cappedVector_eq B vc k q hq.2.1]
  exact capVector_norm B _ _ q hq.2.1 hq.2.2.2.2.2

end ABCFormal.MovingGreen
