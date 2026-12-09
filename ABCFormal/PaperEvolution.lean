import ABCFormal.MovingExactWindow
import ABCFormal.MovingStrip

/-! Real-energy truncation bounds and the fixed-height threshold law for
the actual open Hamiltonian. The uniform estimate ranges over the closed
well and all real observation times. -/

noncomputable section
namespace ABCFormal.PaperEvolution
open MeasureTheory Filter Set Complex ProfileModel ProfileModel.Barrier ProfileEndpoint
open ProfileTransfer ProfileBasis ProfilePoleCap ProfileBox MovingGreen MovingEvolution MovingWindow
open scoped Topology Interval

/-- Absolute convergence with a single tail bound for all spatial points and times. -/
def UniformEnergyIntegral (a : ℝ) (A : ℝ → ℂ → ℂ) : Prop :=
  (∀ x ∈ Icc 0 a, ∀ t : ℝ, IntegrableOn
    (fun E : ℝ => energyPhase E t * (rootEnergy (E:ℂ) * A x E)) (Ioi 0)) ∧
  ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ T ≥ R, ∀ x ∈ Icc 0 a, ∀ t : ℝ,
    (∫ E in Ioi T, ‖energyPhase E t * (rootEnergy (E:ℂ) * A x E)‖) ≤
      C * T ^ (-(1/2:ℝ))

private theorem source_uniform_integral (B : Barrier) (q : ℝ) {J : ℂ → ℂ}
    (han : ∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ J z)
    (hh : ∃ P C : ℝ, 0 ≤ C ∧ ∀ p : ℂ, P ≤ ‖p‖ → |p.im| ≤ 1 →
      ‖p‖ ^ 3 * ‖J (p ^ 2)‖ ≤ C) :
    UniformEnergyIntegral B.a (fun x => B.sourceMultiplier q x J) := by
  let f := neumann B.finite q
  let g := dirichlet B.finite q
  have hf := neumann_initial B.finite q
  have hg := dirichlet_initial B.finite q
  have h0 : B.jost q 0 ≠ 0 := by
    rw [B.jost_zero]
    exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  obtain ⟨R,C,hR,hC,hHigh⟩ := source_uniform_high f g B.well_pos.le B.width_pos.le
    hf hg (B.finite.scale (q ^ 2)) B.a hh
  let D := fun (x t E : ℝ) => energyPhase E t *
    (rootEnergy (E:ℂ) * B.sourceMultiplier q x J E)
  have cont (x t : ℝ) : ContinuousOn (D x t) (Ici 0) := by
    intro E hE
    have hz : 0 ≤ (E:ℂ).re := hE
    have hr := (rootEnergy_regular hz).comp (Complex.continuous_ofReal.continuousAt (x:=E))
    have hw := ((Square.well_analytic 0 x (E:ℂ)).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    have hj := ((han _ hz).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    have hd := ((delta_analytic f g B.a B.d (E:ℂ)).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    have hp : Continuous (fun v : ℝ => energyPhase v t) := by unfold energyPhase; fun_prop
    exact (hp.continuousAt.mul (hr.mul ((hw.mul hj).div (continuousAt_const.mul hd)
      (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
        (real_axis_nonzero f g B.width_pos.le hf hg h0 hE))))).continuousWithinAt
  have high (T : ℝ) (hT : R ≤ T) (x : ℝ) (hx : x ∈ Icc 0 B.a) (t : ℝ) :
      ∀ᵐ E ∂volume.restrict (Ioi T), ‖D x t E‖ ≤ C * E ^ (-(3/2:ℝ)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi T) measurableSet_Ioi] with E hE
    have hp := (zero_lt_one.trans_le (hR.trans hT)).trans hE
    have H := (hHigh (E:ℂ) (hT.trans hE.le) (by simp)).2 x
      (by simpa [abs_of_nonneg hx.1] using hx.2)
    have he : Real.sqrt E ^ 3 = E ^ (3/2:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le]; congr 1; norm_num
    simp only [D,norm_mul,energyPhase_norm,one_mul, Real.rpow_neg hp.le,←div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
    simpa only [ofReal_re,he,sourceMultiplier,norm_mul] using H
  have hR0 := zero_lt_one.trans_le hR
  have tail (T : ℝ) (hT : R ≤ T) (x : ℝ) (hx : x ∈ Icc 0 B.a) (t : ℝ) :
      IntegrableOn (D x t) (Ioi T) := by
    have hpos := hR0.trans_le hT
    apply ((integrableOn_Ioi_rpow_of_lt (a:= -(3/2:ℝ)) (by norm_num) hpos).const_mul C).mono'
    · have hsub : Ioi T ⊆ Ici (0 : ℝ) := fun _ h => hpos.le.trans h.le
      exact ((cont x t).mono hsub).aestronglyMeasurable measurableSet_Ioi
    · exact high T hT x hx t
  constructor
  · intro x hx t
    rw [← Ioc_union_Ioi_eq_Ioi hR0.le, integrableOn_union]
    have hsub : Icc 0 R ⊆ Ici (0 : ℝ) := fun _ h => h.1
    exact ⟨((cont x t).mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self,
      tail R le_rfl x hx t⟩
  · refine ⟨R,2*C,hR0,by positivity,?_⟩
    intro T hT x hx t
    have H := integral_mono_ae (tail T hT x hx t).norm
      ((integrableOn_Ioi_rpow_of_lt (a:= -(3/2:ℝ)) (by norm_num) (hR0.trans_le hT)).const_mul C)
      (high T hT x hx t)
    apply H.trans_eq
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (hR0.trans_le hT)]
    norm_num
    ring

theorem boxed_uniform_energy (B : Barrier) (q : ℝ) : UniformEnergyIntegral B.a (B.multiplier q) :=
  source_uniform_integral B q (fun z _ => projection_analytic B.well_pos.le z) B.boxed_energy_high

theorem capped_uniform_energy (B : Barrier) {e h : ℝ → ℝ} {q : ℝ} (hh : 0 < h q)
    (hr : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0) :
    UniformEnergyIntegral B.a (B.capMultiplier e h q) :=
  source_uniform_integral B q (B.cap_energy_inputs hh hr).1 (B.cap_energy_inputs hh hr).2

private theorem strong_of_ae {a : ℝ} (ha : 0 ≤ a) {U G : ℝ → ℝ → ℂ} {D : ℝ → ℂ}
    (hU : ∀ t, U t =ᵐ[volume.restrict (Ioc 0 a)] G t)
    (hG : Tendsto (fun t : ℝ => errorNorm a (fun x => t^(3/2:ℝ) • G t x) D) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => errorNorm a (fun x => t^(3/2:ℝ) • U t x) D) atTop (𝓝 0) := by
  apply hG.congr
  intro t
  unfold errorNorm
  apply congrArg Real.sqrt
  rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le ha]
  apply integral_congr_ae
  filter_upwards [hU t] with x hx
  rw [hx]

/-- Strong convergence for the unitary group at every fixed height and for
the actual normalized cap branch at each height where it exists. -/
theorem boxed_unitary_strong (B : Barrier) (q : ℝ) :
    Tendsto (fun t : ℝ => errorNorm B.a
      (fun x => t^(3/2:ℝ) • (halfLineUnitaryEvolution B q t (boxedState B)) x)
      (fun x => fourierLead (B.multiplier q x 0))) atTop (𝓝 0) :=
  strong_of_ae B.well_pos.le (fun t => boxed_evolution_eq_green B q t)
    (B.boxedGreenEvolution_strong q)

theorem capped_unitary_strong (B : Barrier) {vc : ℝ} {k : ℝ → ℝ} (g : B.CappedGround vc k) :
    ∀ᶠ q in atTop, Tendsto (fun t : ℝ => errorNorm B.a
      (fun x => t^(3/2:ℝ) • (halfLineUnitaryEvolution B q t (cappedVector B vc k q)) x)
      (fun x => fourierLead (B.capMultiplier (fun s => k s ^ 2) (fun s => rootH vc s (k s)) q x 0)))
      atTop (𝓝 0) := by
  filter_upwards [g.mode, B.capped_ground_strong g] with q hq hs
  apply strong_of_ae B.well_pos.le _ hs.1
  intro t
  rw [cappedVector_eq B vc k q hq.2.1]
  exact capped_evolution_eq_green B (q:=q) (e:=fun s => k s ^ 2) (h:=fun s => rootH vc s (k s))
    hq.2.1 hq.2.2.2.2.1 t

/-- The statement applies at each positive matched height separately. -/
theorem matched_unitary_strong (B : Barrier) {e h : ℝ → ℝ} {q : ℝ}
    (hh : 0 < h q)
    (hr : (B.regular q).v (e q) (B.a+B.d) + (h q:ℂ)*(B.regular q).y (e q) (B.a+B.d) = 0) :
    Tendsto (fun t : ℝ => errorNorm B.a
      (fun x => t^(3/2:ℝ) • (halfLineUnitaryEvolution B q t (cappedState B e h q hh)) x)
      (fun x => fourierLead (B.capMultiplier e h q x 0))) atTop (𝓝 0) :=
  strong_of_ae B.well_pos.le (capped_evolution_eq_green B hh hr) (B.capGreenEvolution_strong hh hr)

/-- Nonvanishing of the threshold coefficient for the normalized matched
cap at the given height. Its Robin numerator is strictly positive at zero
energy by backwards propagation through the nonnegative barrier. -/
theorem matched_lead_ne_zero (B : Barrier) {e h : ℝ → ℝ} {q x : ℝ}
    (hh : 0 < h q) (he : 0 ≤ e q)
    (hr : (B.regular q).v (e q) (B.a+B.d) + (h q:ℂ)*(B.regular q).y (e q) (B.a+B.d) = 0)
    (hv : (B.regular q).y (e q) (B.a+B.d) ≠ 0) (hx : 0<x) :
    fourierLead (B.capMultiplier e h q x 0) ≠ 0 := by
  let H := B.finite
  have hd := right_mem_Icc.mpr B.width_pos.le
  have hp := positive_monotone B.finite B.nonneg q
  have hn : ∀ t ∈ Icc 0 B.d, 0<n H q 0 t := by
    intro t ht
    simpa [n,c,H] using zero_lt_one.trans_le (hp.1 t ht)
  have hN : 0 ≤ dn H q 0 B.d + h q*n H q 0 B.d := by
    apply add_nonneg _ (mul_nonneg hh.le (hn _ hd).le)
    simpa [dn,v,H] using hp.2.1 B.d hd
  have hleft := cap_barrier_positive (h:=h q)
    (Complex.continuous_re.comp ((neumann H q).cy ((0:ℂ)^2)))
    (Complex.continuous_re.comp ((dirichlet H q).cy ((0:ℂ)^2)))
    (fun t _ => Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (((neumann H q).dy ((0:ℂ)^2) t).mono Ioi_subset_Ici_self))
    (fun t _ => Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (((dirichlet H q).dy ((0:ℂ)^2) t).mono Ioi_subset_Ici_self))
    (fun t ht => real_det H q 0 ht.1) hn hN (left_mem_Icc.mpr B.width_pos.le)
  have hL : 0 < ds H q 0 B.d + h q*s H q 0 B.d := by
    simpa [capLeft,n,s,dn,ds,(neumann_initial H q 0).1,(dirichlet_initial H q 0).1] using hleft
  have hR : (h q:ℂ) * exitY (neumann H q) (dirichlet H q) B.a B.d 0 +
      exitD (neumann H q) (dirichlet H q) B.a B.d 0 ≠ 0 := by
    intro hz
    have hfull := add_pos_of_nonneg_of_pos (mul_nonneg B.well_pos.le hN) hL
    have H0 := congrArg Complex.re hz
    simp [exitY,exitD,Square.well_zero,Square.wellD_zero,Square.h] at H0
    simp [n,dn,s,ds] at hfull
    nlinarith
  have hw : MovingBottom.capWeight B e h q ≠ 0 := by
    apply mul_ne_zero _ (div_ne_zero hv (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (B.capMass_pos hh hv)).ne'))
    rw [←ofReal_pow,←ofReal_add]
    exact ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) he).ne'
  have hEn : B.capEnergy e h q 0 ≠ 0 := by
    intro h
    have hp := MovingBottom.cap_pairing B hr 0 (by simp [hh.ne'])
    rw [h,mul_zero] at hp
    exact (mul_ne_zero hw hR) hp.symm
  apply (fourierLead_ne_zero_iff _).mpr
  have hden := pair (neumann B.finite q) (dirichlet B.finite q) B.a B.d 0
  change B.jost q 0 * B.jost q (-0) = _ at hden
  simp only [neg_zero,zero_pow (by decide : (2:ℕ)≠0),B.jost_zero] at hden
  apply div_ne_zero _ (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) _)
  · apply mul_ne_zero _ hEn
    simpa [Square.well_zero,Square.h] using ofReal_ne_zero.mpr hx.ne'
  · rw [← hden]
    exact mul_ne_zero (ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne')
      (ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne')

/-- The density used in the paper has a value at the interface itself.
Its contour identity also applies there, independently of the a.e.
representative chosen for the unitary wave. -/
theorem capped_closed_well_contour (B : Barrier) {P : ℝ → ℂ} (hp : B.GroundPole P)
    {k : ℝ → ℝ} {vc : ℝ} (g : B.CappedGround vc k) :
    let e := fun q => k q ^ 2
    let h := fun q => rootH vc q (k q)
    let A := B.capMultiplier e h
    ∀ᶠ q in atTop, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Icc 0 B.a,
      fullFourier (fun z => rootEnergy z * A q x z) t =
        exp (-I*(P q)^2*t) * (factor (P q) (B.spatialSlope q (P q)) (deriv (B.wall q) (P q)) *
        mode (P q) x * B.capSource e h q (P q)) + movingCut A P q x t +
        MovingContour.horizontal (fun z => rootEnergy z * A q x z) (2*Gamma P q) t := by
  dsimp only
  filter_upwards [B.ground_strip_geometry hp, g.mode] with q H hk t ht x _
  obtain ⟨ha,hh⟩ := B.cap_energy_inputs (e:=fun q => k q ^ 2) (h:=fun q => rootH vc q (k q)) hk.2.1 hk.2.2.2.2.1
  let e := fun q => k q ^ 2
  let h := fun q => rootH vc q (k q)
  have hρ : B.stripSource q x (B.capEnergy e h q) = fun z => rootEnergy z * B.capMultiplier e h q x z := rfl
  have hA : B.sourceMultiplier q x (B.capEnergy e h q) = B.capMultiplier e h q x := rfl
  have he := B.source_shift H.momentum_pos H.energy_pos H.above_bottom H.below_axis H.thin ht H.root H.simple H.only ha hh x
  rw [hρ, hA, capEnergy_sq] at he
  simpa only [e,h,movingCut,neg_mul,sub_eq_add_neg] using he

end ABCFormal.PaperEvolution
