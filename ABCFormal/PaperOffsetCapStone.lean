import ABCFormal.PaperOffsetCapBoundary
import ABCFormal.PaperOffsetRemoval
import ABCFormal.PaperPositiveStone

/-! For the step with a lowered exterior the cap Fourier density generates
the genuine unitary survival matrix element of the normalized preparation. -/
noncomputable section
namespace ABCFormal.PaperOffset.CapSolve
open Set Filter MeasureTheory Complex Twilight MovingEvolution CapWave
open scoped Topology ENNReal

private theorem cap_stone_of_boundary {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (hh : 0<h) (hN : 0 < Real.sqrt (capNormSq a h))
    (disp : b^2-h^2=a^2+s^2) (match' : a*Real.cos a = -h*Real.sin a)
    (lim : ∀ w : ℝ, 0≤w →
      let f := vector L a h hL.le hh
      Tendsto (fun v : ℕ×ℝ => scalarJump (family s b L) 0 f f v.2 (stoneHeight v.1))
        (atTop ×ˢ 𝓝 w) (𝓝 (2*(Real.pi:ℂ)*I*((Real.sqrt w:ℂ)*capSurvivalFactor s b L a h w))))
    (t : ℝ) :
    let f := vector L a h hL.le hh
    @inner ℂ HalfLineSpace _ f (halfLineUnitaryEvolution (family s b L) 0 t f) =
      fullFourier (fun z => energySqrt z*capSurvivalFactor s b L a h z) t := by
  apply positive_stone_fourier _ _ (family_nonnegative s b L) _ _
    (fun w hw => cap_factor_continuous_real hs hb hL hh hN hw) _ lim
  obtain ⟨R,C,hR,hC,high⟩ := cap_high_uniform_of_identity (s:=s) (b:=b) (L:=L) 0 hh hN
    (capSpectrum_identity hh disp match')
  refine ⟨R,C,hR,hC,fun w hw => ?_⟩
  exact (high 0 (by norm_num) (w:ℂ) hw (by simp)).2.2

/-- Spectral representation of the normalized capped survival amplitude of the
actual nonnegative half-line Hamiltonian, on the entire energy half-line. -/
theorem capped_unitary_survival {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (ha : 0<a) (hh : 0<h) (hN : 0 < Real.sqrt (capNormSq a h))
    (disp : b^2-h^2=a^2+s^2) (match' : a*Real.cos a = -h*Real.sin a) (t : ℝ) :
    let f := vector L a h hL.le hh
    @inner ℂ HalfLineSpace _ f (halfLineUnitaryEvolution (family s b L) 0 t f) =
      fullFourier (fun z => energySqrt z*capSurvivalFactor s b L a h z) t := by
  apply cap_stone_of_boundary hs hb hL hh hN disp match' _ t
  intro w hw
  obtain ⟨P,M,hP,hM,hPe,hMe,jump⟩ :=
    scalar_regularized_jump hs hb hL ha hh disp match' (Real.sqrt_nonneg w)
  have lim := boundary_of_germs hL hh disp match' hw hP.continuousAt hM.continuousAt hPe hMe
  rw [jump,← Complex.ofReal_pow,Real.sq_sqrt hw] at lim
  simpa only [mul_assoc] using lim

/-- For fixed offset and width, the actual capped survival amplitude has a
nonzero threshold coefficient for all sufficiently large barrier heights. -/
theorem capped_unitary_endpoint {s L : ℝ} (hs : 0≤s) (hL : 0<L) :
    ∀ᶠ b : ℝ in atTop, ∃ hh : 0 < capK s b,
      let a := capA s b
      let h := capK s b
      let f := vector L a h hL.le hh
      let C := fourierLead (capSurvivalFactor s b L a h 0)
      C≠0 ∧ Tendsto (fun t : ℝ => t^(3/2:ℝ) •
        @inner ℂ HalfLineSpace _ f (halfLineUnitaryEvolution (family s b L) 0 t f))
        atTop (𝓝 C) := by
  have hn := (capNormSq_limit s).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have ha := (cap_parameters_limit s).1.eventually (lt_mem_nhds Real.pi_pos)
  filter_upwards [hn,ha,cap_parameters_equations s,eventually_gt_atTop (0:ℝ),
    capped_first_full_endpoints (x:=1) hs hL zero_lt_one] with b npos apos eqs bpos endpoint
  refine ⟨eqs.1,endpoint.2.1,?_⟩
  exact endpoint.2.2.congr (fun t => congrArg (t^(3/2:ℝ) • ·)
    (capped_unitary_survival hs bpos hL apos eqs.1 (Real.sqrt_pos.mpr npos)
      eqs.2.1 eqs.2.2 t).symm)

end ABCFormal.PaperOffset.CapSolve
