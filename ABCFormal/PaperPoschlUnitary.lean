import ABCFormal.PaperPoschlSurvivalResolvent
import ABCFormal.PaperPoschlResolvent
import ABCFormal.PaperDirichletFamily
import ABCFormal.PoschlCapGreenFourier
import ABCFormal.MovingBoundaryRoot

/-! At fixed barrier height the Green density on the full positive energy axis
is the survival density of the open Hamiltonian for the normalized crest-capped
preparation. The proof uses local convergence of the actual resolvent jumps,
including the threshold, and undamped Stone inversion. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex MeasureTheory Twilight MovingEvolution MovingBoundary PoschlTeller
open scoped Topology ENNReal

private def realEnergyJump (g B : ℝ) (ψ : ℝ → ℝ) (E : ℝ) : ℂ :=
  projectedResolvent g B ψ (Real.sqrt E:ℂ) - projectedResolvent g B ψ (-(Real.sqrt E:ℂ))

private def jumpScale : ℂ := 2*(Real.pi:ℂ)*I

private theorem jumpScale_ne : jumpScale≠0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

/-- A nonzero threshold limit ensures that the ordinary Bochner integral of
the Green density exists. At each time a unit-modulus phase preserves its L¹ norm. -/
private theorem integrable_jump_from_endpoint {g B : ℝ} {ψ : ℝ → ℝ} {C : ℂ}
    (hC : C≠0) (hJ : Continuous (realEnergyJump g B ψ))
    (hpos : ∀ E>0, realEnergyJump g B ψ E = jumpScale*greenProjection g B ψ (Real.sqrt E))
    (hlim : Tendsto (fun t : ℝ => t^(3/2:ℝ) • ∫ E in Ioi (0:ℝ),
      Complex.exp (-I*(E:ℂ)*t)*greenProjection g B ψ (Real.sqrt E)) atTop (𝓝 C)) :
    Integrable (realEnergyJump g B ψ) := by
  obtain ⟨t,ht⟩ := (hlim.eventually_ne hC).exists
  let w := fun E : ℝ => Complex.exp (-I*(E:ℂ)*t)*greenProjection g B ψ (Real.sqrt E)
  have hi : IntegrableOn w (Ioi 0) := by
    by_contra h
    exact ht (by change t^(3/2:ℝ) • (∫ E in Ioi (0:ℝ),w E)=0;rw [integral_undef h,smul_zero])
  have hj : IntegrableOn (realEnergyJump g B ψ) (Ioi 0) := by
    apply (hi.norm.const_mul ‖jumpScale‖).mono' hJ.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with E hE
    rw [hpos E hE,norm_mul]
    simp only [w,norm_mul,norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.neg_re,mul_zero,zero_mul,sub_zero,neg_zero,Real.exp_zero,one_mul,le_refl]
  have hzero {E : ℝ} (he : E≤0) : realEnergyJump g B ψ E=0 :=
    by simp [realEnergyJump,Real.sqrt_eq_zero_of_nonpos he]
  rw [← integrable_indicator_iff measurableSet_Ioi] at hj
  refine hj.congr (Eventually.of_forall fun E => ?_)
  by_cases hE : 0<E
  · exact indicator_of_mem hE _
  · rw [indicator_of_notMem (show E∉Ioi (0:ℝ) from hE),hzero (le_of_not_gt hE)]

set_option maxHeartbeats 450000 in
theorem full_survival_unitary {q c eig A : ℝ} {ψ dψ : ℝ → ℝ} (hc : 0<c)
    (hq : max 6 (A+6)≤q) (hB : preparationRadius c A≤Real.log (c*q))
    (h : CappedPreparation q (Real.log (c*q)) eig A ψ dψ) :
    let B := Real.log (c*q)
    let D := DirichletFamily.fixed _ (scatteringPotential_memLp (sq_nonneg q) B)
    ∃ F : HalfLineSpace, ((F : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => (ψ x:ℂ)) ∧
      ‖F‖=1 ∧
      (∀ t : ℝ, @inner ℂ HalfLineSpace _ F (halfLineUnitaryEvolution D 0 t F) =
        ∫ E in Ioi (0:ℝ), Complex.exp (-I*(E:ℂ)*t)*greenProjection (q^2) B ψ (Real.sqrt E)) ∧
      Tendsto (fun t : ℝ => t^(3/2:ℝ) • @inner ℂ HalfLineSpace _ F
        (halfLineUnitaryEvolution D 0 t F)) atTop (𝓝 (fourierLead (fullSurvivalDensity (q^2) B ψ 0))) ∧
      fourierLead (fullSurvivalDensity (q^2) B ψ 0)≠0 := by
  let B := Real.log (c*q)
  let g := q^2
  have hg : 0≤g := sq_nonneg q
  let hv := scatteringPotential_memLp hg B
  let D := DirichletFamily.fixed _ hv
  let hψ := h.cont
  have h₂r : MemLp ψ 2 halfLineMeasure := (memLp_two_iff_integrable_sq h.cont.aestronglyMeasurable).mpr h.mass_int
  let h₂ := h₂r.ofReal (K:=ℂ)
  let F := h₂.toLp (fun x => (ψ x:ℂ))
  have hb : 0≤B := (show 0≤preparationRadius c A from zero_le_one.trans (le_max_left ..)).trans hB
  obtain ⟨K,hK,hdec⟩ := capped_exp4_bound hb hq h
  have hi : IntegrableOn (fun x => Real.exp x*‖ψ x‖) (Ioi 0) := by
    apply ((integrableOn_exp_neg_Ioi 0).const_mul K).mono'
      ((Real.continuous_exp.mul h.cont.norm).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    simp only [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    calc
      _ ≤ Real.exp x*(K*Real.exp (-(4*x))) := mul_le_mul_of_nonneg_left (hdec x hx.le) (Real.exp_pos _).le
      _ = K*Real.exp (-(3*x)) := by rw [mul_left_comm,← Real.exp_add]; congr 2;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [show 0<x from hx])) hK
  let P := projectedResolvent g B ψ
  have cP (r : ℝ) : ContinuousAt P (r:ℂ) := projected_continuousAt hg B hψ hi (by norm_num)
    (rightJost_ne_real hg B r 0)
  have cPm (r : ℝ) : ContinuousAt P (-(r:ℂ)) := by simpa using cP (-r)
  let J := realEnergyJump g B ψ
  have cJ : Continuous J := by
    apply continuous_iff_continuousAt.mpr
    intro E
    have h₁ : ContinuousAt (fun e : ℝ => P (Real.sqrt e:ℂ)) E :=
      (cP (Real.sqrt E)).comp (f:=fun e : ℝ => (Real.sqrt e:ℂ)) (by fun_prop)
    have h₂' : ContinuousAt (fun e : ℝ => P (-(Real.sqrt e:ℂ))) E :=
      (cPm (Real.sqrt E)).comp (f:=fun e : ℝ => -(Real.sqrt e:ℂ)) (by fun_prop)
    exact h₁.sub h₂' 
  have plus (E : ℝ) (he : 0<E) : J E=jumpScale*greenProjection g B ψ (Real.sqrt E) := by
    have h' := (div_eq_iff jumpScale_ne).mp (projected_jump hg B hψ hi (Real.sqrt_pos.mpr he))
    simpa only [J,realEnergyJump,mul_comm] using h'
  obtain ⟨hC,hlim⟩ := fullCapFourier hc hq hB h
  have hJ := integrable_jump_from_endpoint hC cJ plus hlim
  have hnonneg : ∀ u : (closedHalfLineHamiltonian D 0).domain,
      0 ≤ (@inner ℂ HalfLineSpace _ (u:HalfLineSpace) (closedHalfLineHamiltonian D 0 u)).re := by
    rw [show closedHalfLineHamiltonian D 0=PaperGreen.hamiltonian _ hv from PaperDirichletFamily.hamiltonian_eq hv 0]
    exact PaperGreen.hamiltonian_nonnegative _ hv (Eventually.of_forall fun x => div_nonneg hg (sq_nonneg _))
  have heq (t : ℝ) : @inner ℂ HalfLineSpace _ F (halfLineUnitaryEvolution D 0 t F) =
      ∫ E in Ioi (0:ℝ), Complex.exp (-I*(E:ℂ)*t)*greenProjection g B ψ (Real.sqrt E) := by
    have limits (E : ℝ) (he : 0≤E) :
        Tendsto (fun v : ℕ×ℝ => scalarJump D 0 F F v.2 (stoneHeight v.1)) (atTop ×ˢ 𝓝 E) (𝓝 (J E)) := by
      let k := fun b (v : ℕ×ℝ) => momentum b v.2 (stoneHeight v.1)
      have hE : Tendsto (fun v : ℕ×ℝ => v.2) (atTop ×ˢ 𝓝 E) (𝓝 E) := tendsto_snd
      have hEta : Tendsto (fun v : ℕ×ℝ => stoneHeight v.1) (atTop ×ˢ 𝓝 E) (𝓝 0) :=
        stoneHeight_zero.comp (tendsto_fst (f:=atTop (α:=ℕ)) (g:=𝓝 E))
      have hpair : Tendsto (fun v : ℕ×ℝ => (v.2,stoneHeight v.1)) (atTop ×ˢ 𝓝 E) (𝓝 (E,0)) :=
        hE.prodMk_nhds hEta
      have hk (b : Bool) : Tendsto (k b) (atTop ×ˢ 𝓝 E) (𝓝 (momentum b E 0)) := by
        let m : ℝ×ℝ → ℂ := fun x => momentum b x.1 x.2
        change Tendsto (m ∘ (fun v : ℕ×ℝ => (v.2,stoneHeight v.1))) _ (𝓝 (m (E,0)))
        exact Tendsto.comp (g:=m) (f:=fun v : ℕ×ℝ => (v.2,stoneHeight v.1))
          ((momentum_continuous b).tendsto (E,0)) hpair
      have hI (b : Bool) : ∀ᶠ v : ℕ×ℝ in atTop ×ˢ 𝓝 E, ((k b v).im)<1/2 :=
        ((Complex.continuous_im.continuousAt.tendsto.comp (hk b))).eventually_lt_const
          (by cases b <;> simp [momentum_at_nonneg _ he])
      have hcP (b : Bool) : ContinuousAt P (momentum b E 0) := by
        cases b <;> simp only [momentum_at_nonneg _ he,Bool.false_eq_true,ite_false,ite_true]
        · exact cPm _
        · exact cP _
      have hT := ((hcP true).tendsto.comp (hk true)).sub ((hcP false).tendsto.comp (hk false))
      have h0 : P (momentum true E 0)-P (momentum false E 0)=J E := by
        simp [P,J,realEnergyJump,momentum_at_nonneg _ he]
      rw [h0] at hT
      apply hT.congr'
      filter_upwards [hI true,hI false] with v hposim hnegim
      have hη := stoneHeight_pos v.1
      have hh (b : Bool) : ((k b v)^2).im≠0 := by
        rw [show (k b v)^2=_ from momentum_sq b v.2 hη.le]; cases b <;> simp [energyPoint,hη.ne']
      have hplus := projected_actual_resolvent hg B hψ hi h₂ (momentum_im_pos true v.2 hη) hposim (hh true)
      have hminus := projected_actual_resolvent hg B hψ hi h₂ (momentum_im_pos false v.2 hη) hnegim (hh false)
      simp only [momentum_sq _ _ hη.le,energyPoint,ite_true,Bool.false_eq_true,ite_false,ofReal_neg,neg_mul,
        ← sub_eq_add_neg] at hplus hminus
      have sub_apply (A D : HalfLineSpace →L[ℂ] HalfLineSpace) (u : HalfLineSpace) :
          (A-D) u = A u - D u := rfl
      dsimp only [scalarJump,actualResolventJump]
      rw [sub_apply,inner_sub_right]
      rw [totalHalfLineResolvent_of_nonreal _ _ _ (by simp [hη.ne']),
        totalHalfLineResolvent_of_nonreal _ _ _ (by simp [hη.ne']),hplus,hminus]
      rfl
    have H := PaperDirichletFamily.positive_stone D 0 hnonneg F F cJ hJ
      (fun E he => by simp [J,realEnergyJump,Real.sqrt_eq_zero_of_nonpos he.le]) limits t
    rw [H,← integral_const_mul]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with E
    by_cases hE : 0<E
    · rw [indicator_of_mem (show E∈Ioi (0:ℝ) from hE),plus E hE]
      change (1/jumpScale)*(_*(jumpScale*_))=_
      field_simp [jumpScale_ne]
    · have hzero : J E=0 := by simp [J,realEnergyJump,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hE)]
      rw [hzero,mul_zero,mul_zero,indicator_of_notMem (show E∉Ioi (0:ℝ) from hE)]
  have hinner : @inner ℂ HalfLineSpace _ F F = ((∫ x, ψ x ^ 2 ∂halfLineMeasure : ℝ):ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    change F x=(ψ x:ℂ) at hx
    rw [hx,RCLike.inner_apply',Complex.conj_ofReal,Complex.ofReal_pow,pow_two]
  have hsq := norm_sq_eq_re_inner (𝕜:=ℂ) F
  have hnorm : (∫ x, ψ x^2 ∂halfLineMeasure)=1 := h.normalized
  rw [hinner,hnorm,Complex.ofReal_one,RCLike.one_re] at hsq
  exact ⟨F,h₂.coeFn_toLp,by nlinarith [norm_nonneg F],heq,hlim.congr (fun t => by rw [heq t]),hC⟩

end ABCFormal.PoschlSeries
