import ABCFormal.OffsetResult
import ABCFormal.SquareJump

/-! At two fixed interior points both first-mode sines are strictly positive.
The coefficient ten is therefore also obtained by comparing the actual local
Green residue to the endpoint amplitude of the pointwise Green jump. -/
noncomputable section
namespace ABCFormal.OffsetPoint
open Filter Twilight ABCFormal.OffsetResult
open scoped Topology

def pointPole (s L x y b : ℝ) (k : ℂ) : ℝ :=
  ‖OffsetResidue.signedResidue s L (parameters s L b k) *
    Complex.sin (k*x)*Complex.sin (k*y)‖

def pointTail (s b L x y : ℝ) : ℝ := ‖fourierLead (Square.densityFactor s b L x y 0)‖

theorem pointTail_eq {s b L x y : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L) (hx : 0<x) (hy : 0<y) :
    pointTail s b L x y = Square.tail s b L
      ((Real.sqrt Real.pi/2)*Square.h s x*Square.h s y/Real.pi) := by
  have hp : ‖Complex.exp (-(3*(Real.pi:ℂ)/4)*Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
  rw [pointTail, fourierLead_phase,norm_mul,hp,one_mul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤Real.sqrt Real.pi/2), Square.densityFactor_zero hb.ne']
  rw [Complex.norm_real,Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos (Square.h_pos hs hx) (Square.h_pos hs hy))
    (mul_pos Real.pi_pos (sq_pos_of_pos (Square.slope_pos hs hb hL)))),Square.tail]
  ring

theorem point_envelope_ten {s L x y : ℝ} (hs : 0≤s) (hL : 0<L)
    (hx : 0<x) (hx' : x<1) (hy : 0<y) (hy' : y<1) :
    ∃ k : ℝ → ℂ, Tendsto k atTop (𝓝 (Real.pi:ℂ)) ∧
      (∀ᶠ b : ℝ in atTop,
        Tendsto (fun w : ℂ => (k b^2-w^2)*OffsetResidue.matchedGreen s L (parameters s L b (k b)).1 x y w)
        (𝓝[≠] (k b)) (𝓝 (OffsetResidue.signedResidue s L (parameters s L b (k b)) *
          Complex.sin (k b*x)*Complex.sin (k b*y)))) ∧
      Tendsto (fun b : ℝ => Action.lateRoot (Action.balanceData (pointPole s L x y b (k b))
        (pointTail s b L x y) (outgoingEnergyWidth (k b)))/(b*L)) atTop (𝓝 10) := by
  obtain ⟨k,p,hk,hp,hdisp,hpdef,hscaled,hz⟩ := OffsetBranch.exists_physical_offset_ground s L hL
  have hparams : Tendsto (fun b : ℝ => parameters s L b (k b)) atTop
      (𝓝 (modeReference (Real.pi:ℂ))) :=
    ((physical_parameters_tendsto hL).comp (OffsetBranch.physical_height_tendsto s)).prodMk_nhds hk
  have hsin {z : ℝ} (hz : 0<z) (hz' : z<1) : Complex.sin ((Real.pi:ℂ)*z) ≠ 0 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by simpa using mul_lt_mul_of_pos_left hz' Real.pi_pos)).ne'
  have ha := (((OffsetResidue.signedResidue_limit (L:=(L:ℂ)) (OffsetResidue.first_slit s)
    (by simp)).comp hparams).mul (Complex.continuous_sin.continuousAt.tendsto.comp (hk.mul_const (x:ℂ)))).mul
    (Complex.continuous_sin.continuousAt.tendsto.comp (hk.mul_const (y:ℂ)))
  have hN := div_pos (mul_pos (mul_pos (by positivity : 0<Real.sqrt Real.pi/2)
    (Square.h_pos hs hx)) (Square.h_pos hs hy)) Real.pi_pos
  have hA := norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ)≠0) (hsin hx hx')) (hsin hy hy'))
  have hT := OffsetPole.first_twilight_of_matching hs hL hN hA
    (by positivity : 0<Real.sqrt (Real.pi^2+s^2)) ha.norm hk hp (Filter.Eventually.of_forall hdisp) hz
  refine ⟨k,hk,?_,?_⟩
  · filter_upwards [hparams.eventually (OffsetResidue.near_first_kernel_residue s L),hscaled]
      with b hres h0
    exact hres h0 x y
  · apply hT.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    rw [pointTail_eq hs hb hL hx hy]
    rfl

end ABCFormal.OffsetPoint
