import ABCFormal.PaperOffsetCapPair
import ABCFormal.PaperOffsetColumns
import ABCFormal.PaperOffsetBoundary

/-! The two nonreal physical cap matrix elements approach the two local
continuations. Their jump supplies the boundary datum for Stone inversion. -/
noncomputable section
namespace ABCFormal.PaperOffset.CapSolve
open Complex Set Filter MeasureTheory Twilight Square MovingBoundary MovingEvolution
open scoped Topology ENNReal

theorem family_nonnegative (s b L : ℝ) (u : (closedHalfLineHamiltonian (family s b L) 0).domain) :
    0 ≤ (@inner ℂ HalfLineSpace _ (u:HalfLineSpace)
      (closedHalfLineHamiltonian (family s b L) 0 u)).re := by
  revert u
  unfold family
  rw [PaperDirichletFamily.hamiltonian_eq]
  apply PaperGreen.hamiltonian_nonnegative
  apply Eventually.of_forall
  intro x
  dsimp [potential,ProfileTransfer.join]
  split_ifs <;> positivity

private theorem sheet_matrix {s b L a h : ℝ} (hL : 0<L) (hh : 0<h)
    (hdisp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a)
    (w η : ℝ) (hη : 0<η) (upper : Bool) :
    let p := momentum upper w η
    let f := vector L a h hL.le hh
    @inner ℂ _ _ f (totalHalfLineResolvent (family s b L) 0 (energyPoint w (if upper then η else -η)) f) =
      scalar s b L a h p := by
  let p := momentum upper w η
  have sq := momentum_sq upper w hη.le
  have hn : (p^2).im≠0 := by
    change (momentum upper w η ^ 2).im ≠0
    rw [sq]
    cases upper <;> simp [energyPoint,hη.ne']
  have hi := momentum_im_pos upper w hη
  have hzero : p≠0 := fun hz => by change 0 < p.im at hi; simp [hz] at hi
  dsimp only
  rw [←sq,totalHalfLineResolvent_of_nonreal _ _ _ hn]
  exact physical_scalar hL hh hdisp hm hi hn (PaperOffsetColumns.physical_wall_nonzero s b L hL hzero hi.le)

theorem nonreal_jump {s b L a h : ℝ} (hL : 0<L) (hh : 0<h)
    (hdisp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a)
    (w η : ℝ) (hη : 0<η) :
    let f := vector L a h hL.le hh
    scalarJump (family s b L) 0 f f w η =
      scalar s b L a h (momentum true w η)-scalar s b L a h (momentum false w η) := by
  have hp := sheet_matrix hL hh hdisp hm w η hη true
  have hn := sheet_matrix hL hh hdisp hm w η hη false
  dsimp only
  unfold scalarJump actualResolventJump
  rw [sub_apply,inner_sub_right]
  simpa only [Bool.false_eq_true,ite_false,ite_true,energyPoint,ofReal_neg,neg_mul,←sub_eq_add_neg]
    using congrArg₂ (·-·) hp hn

/-- Transfer analytic continuation through the apparent cap eigenvalue
pole to the off-axis resolvent boundary limit. -/
theorem boundary_of_germs {s b L a h : ℝ} (hL : 0<L) (hh : 0<h)
    (hdisp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a)
    {w : ℝ} (hw : 0≤w) {P M : ℂ→ℂ}
    (cp : ContinuousAt P (Real.sqrt w:ℂ)) (cm : ContinuousAt M (-(Real.sqrt w:ℂ)))
    (ep : ∀ᶠ p in 𝓝 (Real.sqrt w:ℂ), E s a-p^2≠0 → P p=scalar s b L a h p)
    (em : ∀ᶠ p in 𝓝 (-(Real.sqrt w:ℂ)), E s a-p^2≠0 → M p=scalar s b L a h p) :
    let f := vector L a h hL.le hh
    Tendsto (fun v : ℕ×ℝ => scalarJump (family s b L) 0 f f v.2 (stoneHeight v.1))
      (atTop ×ˢ 𝓝 w) (𝓝 (P (Real.sqrt w:ℂ)-M (-(Real.sqrt w:ℂ)))) := by
  have ht : Tendsto (fun v : ℕ×ℝ => (v.2,stoneHeight v.1)) (atTop ×ˢ 𝓝 w) (𝓝 (w,0)) :=
    tendsto_snd.prodMk_nhds (stoneHeight_zero.comp tendsto_fst)
  have side (upper : Bool) := ((momentum_continuous upper).tendsto (w,0)).comp ht
  have tp := side true
  have tm := side false
  simp only [momentum_at_nonneg _ hw,ite_true,Bool.false_eq_true,ite_false] at tp tm
  apply ((cp.tendsto.comp tp).sub (cm.tendsto.comp tm)).congr'
  filter_upwards [tp.eventually ep,tm.eventually em] with v hp hn
  have diff (upper : Bool) : E s a-(momentum upper v.2 (stoneHeight v.1))^2 ≠0 := by
    intro he
    have hi := congrArg Complex.im (sub_eq_zero.mp he)
    rw [momentum_sq upper _ (stoneHeight_pos _).le] at hi
    change 0 = _ at hi
    cases upper <;> simp [energyPoint,(stoneHeight_pos _).ne'] at hi; linarith [stoneHeight_pos v.1]
  rw [nonreal_jump hL hh hdisp hm _ _ (stoneHeight_pos _)]
  exact congrArg₂ (·-·) (hp (diff true)) (hn (diff false))

theorem cap_factor_continuous_real {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b)
    (hL : 0<L) (hh : 0<h) (hN : 0 < Real.sqrt (CapWave.capNormSq a h)) {w : ℝ} (hw : 0≤w) :
    ContinuousAt (CapWave.capSurvivalFactor s b L a h) (w:ℂ) := by
  have hE : (h:ℂ)^2+(w:ℂ)≠0 := by
    exact_mod_cast (show h^2+w≠0 from (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) hw).ne')
  have hw' : Square.delta s b L (w:ℂ)≠0 := Square.delta_ne_real hs hb hL hw
  exact (((CapWave.capSpectrum_analytic hL.le hE).continuousAt.pow 2).div
    (((continuousAt_const.mul (Square.delta_analytic s b L _).continuousAt).mul continuousAt_const))
      (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hw')
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hN.ne'))))

end ABCFormal.PaperOffset.CapSolve
