import ABCFormal.PaperDirichletFamily
import ABCFormal.PaperOffsetEvolution

/-! Adding a real constant to the potential translates the resolvent and
multiplies the exact unitary evolution by the corresponding scalar phase. -/
noncomputable section
namespace ABCFormal.PaperEnergyTranslation
open Complex MeasureTheory Set Filter Twilight MovingEvolution PaperDirichletFamily
open scoped Topology ENNReal FourierTransform
set_option maxHeartbeats 100000

private theorem graph_shift {V W : ℝ → ℝ} {c : ℝ}
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    (hw : MemLp (fun x => (W x:ℂ)) ∞ halfLineMeasure)
    (he : ∀ᵐ x ∂halfLineMeasure, W x = V x + c) {u v : HalfLineSpace}
    (hg : (u,v) ∈ (PaperGreen.hamiltonian V hv).graph) :
    (u, v + (c:ℂ) • u) ∈ (PaperGreen.hamiltonian W hw).graph := by
  have hm : PaperGreen.potential W hw u = PaperGreen.potential V hv u + (c:ℂ) • u := by
    apply Lp.ext
    filter_upwards [PaperGreen.potential_ae W hw u, PaperGreen.potential_ae V hv u,
      Lp.coeFn_add (PaperGreen.potential V hv u) ((c:ℂ) • u), Lp.coeFn_smul (c:ℂ) u, he]
      with x hx hy hz hs h
    rw [hx, hz, Pi.add_apply, hy, hs, Pi.smul_apply, smul_eq_mul, h, Complex.ofReal_add]
    ring
  obtain ⟨d,hd,hv'⟩ := (PaperGreen.hamiltonian V hv).mem_graph_iff.mp hg
  change (d:HalfLineSpace) = u at hd
  change PaperGreen.potential V hv (d:HalfLineSpace) + Twilight.closedHalfLineHamiltonian 0 0 d = v at hv'
  subst u
  subst v
  refine (PaperGreen.hamiltonian W hw).mem_graph_iff.mpr ⟨d,rfl,?_⟩
  change PaperGreen.potential W hw (d:HalfLineSpace) + Twilight.closedHalfLineHamiltonian 0 0 d =
    (PaperGreen.potential V hv (d:HalfLineSpace) + Twilight.closedHalfLineHamiltonian 0 0 d) + (c:ℂ) • (d:HalfLineSpace)
  exact (congrArg (· + Twilight.closedHalfLineHamiltonian 0 0 d) hm).trans (add_right_comm _ _ _)

/-- The true shifted resolvent evaluated on an arbitrary Hilbert vector. -/
theorem resolvent_shift {V W : ℝ → ℝ} {c : ℝ}
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    (hw : MemLp (fun x => (W x:ℂ)) ∞ halfLineMeasure)
    (he : ∀ᵐ x ∂halfLineMeasure, W x = V x + c) (z : ℂ) (hz : z.im ≠ 0) :
    halfLineResolvent (DirichletFamily.fixed W hw) 0 z hz =
    halfLineResolvent (DirichletFamily.fixed V hv) 0 (z-c) (by simpa using hz) := by
  ext1 f
  let F := DirichletFamily.fixed V hv
  have hz' : (z-(c:ℂ)).im ≠ 0 := by simpa using hz
  let d := halfLineResolventDomain F 0 (z-c) hz' f
  have eq := halfLineResolvent_equation F 0 (z-c) hz' f
  have val : halfLineResolvent F 0 (z-c) hz' f = (d:HalfLineSpace) := rfl
  rw [val] at eq
  change closedHalfLineHamiltonian F 0 d - (z-c) • (d:HalfLineSpace) = f at eq
  have hg : ((d:HalfLineSpace), f+(z-c) • (d:HalfLineSpace)) ∈ (PaperGreen.hamiltonian V hv).graph := by
    rw [← hamiltonian_eq hv 0]
    exact (closedHalfLineHamiltonian F 0).mem_graph_iff.mpr ⟨d,rfl,(sub_eq_iff_eq_add.mp eq)⟩
  have g := graph_shift hv hw he hg
  have eqv : (f+(z-c) • (d:HalfLineSpace))+(c:ℂ) • (d:HalfLineSpace)=z • (d:HalfLineSpace)+f := by
    rw [sub_smul]; abel
  rw [eqv] at g
  exact resolvent_eq_of_graph hw hz g

private theorem jump_shift {V W : ℝ → ℝ} {c : ℝ}
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    (hw : MemLp (fun x => (W x:ℂ)) ∞ halfLineMeasure)
    (he : ∀ᵐ x ∂halfLineMeasure, W x=V x+c) (E η : ℝ) (hη : 0 < η) :
    actualResolventJump (DirichletFamily.fixed W hw) 0 E η =
    actualResolventJump (DirichletFamily.fixed V hv) 0 (E-c) η := by
  unfold actualResolventJump
  have plus (t : ℝ) : ((t:ℂ)+(η:ℂ)*I).im ≠ 0 := by simpa using hη.ne'
  have minus (t : ℝ) : ((t:ℂ)-(η:ℂ)*I).im ≠ 0 := by simpa using (neg_ne_zero.mpr hη.ne')
  rw [totalHalfLineResolvent_of_nonreal _ _ _ (plus E), totalHalfLineResolvent_of_nonreal _ _ _ (minus E),
    totalHalfLineResolvent_of_nonreal _ _ _ (plus (E-c)),totalHalfLineResolvent_of_nonreal _ _ _ (minus (E-c)),
    resolvent_shift hv hw he _ (plus E), resolvent_shift hv hw he _ (minus E)]
  have hp : ((E:ℂ)+(η:ℂ)*I)-c=((E-c:ℝ):ℂ)+η*I := by push_cast; ring
  have hm : ((E:ℂ)-(η:ℂ)*I)-c=((E-c:ℝ):ℂ)-η*I := by push_cast; ring
  simp only [hp,hm]

private def phase (c t : ℝ) := Complex.exp (-I*(c:ℂ)*(t:ℂ))

private theorem phase_norm (c t : ℝ) : ‖phase c t‖=1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

private theorem phase_mul (a b t : ℝ) : phase a t*phase b t=phase (a+b) t := by
  simp only [phase,←Complex.exp_add,Complex.ofReal_add]; congr 1; ring

private theorem weighted_int {F : ℝ → ℂ} (hf : Integrable F) (c : ℝ) :
    Integrable (fun t => phase c t*F t) := by
  have hc : Continuous (phase c) := by unfold phase; fun_prop
  apply hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact Eventually.of_forall fun t => by simp [phase_norm]

private theorem inv_formula (F : ℝ → ℂ) (w : ℝ) :
    𝓕⁻ F w = ∫ t : ℝ, phase (-(2*Real.pi*w)) t * F t := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul,phase]
  congr 2
  push_cast
  ring

private theorem modulate_unique (c : ℝ) {F G : ℝ → ℂ}
    (iF : Integrable F) (iG : Integrable G) (cF : Continuous F) (cG : Continuous G)
    (hft : ∀ w : ℝ, 𝓕⁻ G w = 𝓕⁻ F (w-c/(2*Real.pi))) (t : ℝ) :
    G t = phase c t * F t := by
  let D := fun s : ℝ => G s-phase c s*F s
  have iD : Integrable D := iG.sub (weighted_int iF c)
  have cc : Continuous (phase c) := by unfold phase; fun_prop
  have cD : Continuous D := cG.sub (cc.mul cF)
  have fzero : 𝓕⁻ D = (0 : ℝ → ℂ) := by
    funext w
    let v := w - c/(2*Real.pi)
    have hvw : 2*Real.pi*v = 2*Real.pi*w-c := by dsimp [v]; field_simp
    have heq : 𝓕⁻ G w = 𝓕⁻ F v := hft w
    rw [inv_formula G w, inv_formula F v] at heq
    rw [inv_formula D w]
    calc _ = ∫ t : ℝ, phase (-(2*Real.pi*w)) t * G t - phase (-(2*Real.pi*v)) t * F t := by
               apply integral_congr_ae
               filter_upwards with s
               dsimp only [D]
               rw [mul_sub, ←mul_assoc, phase_mul, hvw]
               rw [show -(2*Real.pi*w)+c = -(2*Real.pi*w-c) by ring]
         _ = 0 := by rw [integral_sub (weighted_int iG _) (weighted_int iF _), heq, sub_self]
  have fourier_zero : 𝓕 D = (0 : ℝ → ℂ) := by
    funext w
    have h := congrFun fzero (-w)
    rwa [Real.fourierInv_eq_fourier_neg,neg_neg] at h
  have ID : Integrable (𝓕 D) := by rw [fourier_zero]; exact integrable_zero .. 
  have hz := iD.fourier_fourierInv_eq ID (cD.continuousAt (x:=t))
  rw [fzero,Real.fourier_real_eq_integral_exp_smul] at hz
  simp only [Pi.zero_apply,smul_zero,integral_zero] at hz
  exact sub_eq_zero.mp hz.symm

/-- Any a.e. constant translation of a bounded real potential gives the
claimed phase for the actual Schrödinger group, for every real time and every
initial vector (including vectors outside the generator domain). -/
theorem unitary_shift {V W : ℝ → ℝ} {c : ℝ}
    (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    (hw : MemLp (fun x => (W x:ℂ)) ∞ halfLineMeasure)
    (he : ∀ᵐ x ∂halfLineMeasure, W x=V x+c) (t : ℝ) (f : HalfLineSpace) :
    halfLineUnitaryEvolution (DirichletFamily.fixed W hw) 0 t f =
      Complex.exp (-I*(c:ℂ)*(t:ℂ)) • halfLineUnitaryEvolution (DirichletFamily.fixed V hv) 0 t f := by
  let P := DirichletFamily.fixed V hv
  let Q := DirichletFamily.fixed W hw
  apply ext_inner_left ℂ
  intro g
  let F := dampedEvolutionMatrixElement P 0 1 f g
  let G := dampedEvolutionMatrixElement Q 0 1 f g
  have hft (w : ℝ) : 𝓕⁻ G w = 𝓕⁻ F (w-c/(2*Real.pi)) := by
    let v := w-c/(2*Real.pi)
    have hvw : 2*Real.pi*v = 2*Real.pi*w-c := by dsimp [v]; field_simp
    have hF := fourierInv_dampedEvolutionMatrixElement P 0 1 v zero_lt_one f g
    have hG := fourierInv_dampedEvolutionMatrixElement Q 0 1 w zero_lt_one f g
    rw [hvw] at hF
    rw [show actualResolventJump Q 0 (2*Real.pi*w) 1 =
        actualResolventJump P 0 (2*Real.pi*w-c) 1 from jump_shift hv hw he _ _ zero_lt_one] at hG
    exact hG.trans hF.symm
  have hD : G t = phase c t * F t := modulate_unique c
    (dampedEvolutionMatrixElement_integrable P 0 1 zero_lt_one f g)
    (dampedEvolutionMatrixElement_integrable Q 0 1 zero_lt_one f g)
    (continuous_dampedEvolutionMatrixElement P 0 1 f g)
    (continuous_dampedEvolutionMatrixElement Q 0 1 f g) hft t
  unfold G F dampedEvolutionMatrixElement at hD
  rw [mul_left_comm] at hD
  rw [inner_smul_right]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hD

/-- The offset model in its original physical energy convention, with
zero potential inside the well and exterior floor -s². -/
def physicalPotential (s q L x : ℝ) : ℝ :=
  if x < 1 then 0 else if x < 1+L then q^2 else -s^2

theorem potential_translation (s q L x : ℝ) :
    physicalPotential s q L x = PaperOffset.shiftedPotential s q L x - s^2 := by
  unfold physicalPotential PaperOffset.shiftedPotential
  split_ifs <;> ring

theorem physical_bounded (s q L : ℝ) :
    MemLp (fun x => (physicalPotential s q L x:ℂ)) ∞ halfLineMeasure := by
  have h := (PaperOffset.shiftedPotential_bounded s q L).sub
    (memLp_top_const (((s^2:ℝ):ℂ)) (μ:=halfLineMeasure))
  simpa only [Pi.sub_def,potential_translation, Complex.ofReal_sub] using! h

theorem offset_unitary (s q L t : ℝ) (f : HalfLineSpace) :
    halfLineUnitaryEvolution (DirichletFamily.fixed (physicalPotential s q L) (physical_bounded s q L)) 0 t f =
      Complex.exp (I*(s:ℂ)^2*t) • halfLineUnitaryEvolution
        (DirichletFamily.fixed (PaperOffset.shiftedPotential s q L) (PaperOffset.shiftedPotential_bounded s q L)) 0 t f := by
  have h := unitary_shift (c := -s^2) (PaperOffset.shiftedPotential_bounded s q L)
    (physical_bounded s q L) (.of_forall fun x => by rw [potential_translation]; ring) t f
  simpa only [Complex.ofReal_neg,Complex.ofReal_pow,neg_mul_neg] using h

end ABCFormal.PaperEnergyTranslation
