import ABCFormal.PaperOffsetSquare
import ABCFormal.ProfileCapExact
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Matching the sine-normalized solution to free waves, including the
energy derivative of the incoming wave and the threshold prefactor. -/
noncomputable section

namespace ABCFormal.PaperSquare
open Filter Set Complex ProfileModel ProfilePole
open scoped Topology

/-- Sine-normalized exterior amplitudes, using their removable values at zero. -/
def outgoing (B : Barrier) (q : ℝ) (p : ℂ) := -I * B.jost q (-p)
def incoming (B : Barrier) (q : ℝ) (p : ℂ) := I * B.jost q p

/-- Matching the value and spatial slope at the exit gives both amplitudes. -/
theorem match_exit (B : Barrier) (q : ℝ) {p : ℂ} (hp : p ≠ 0) :
    outgoing B q p = value B.transfer B.a q p - I * slope B.transfer B.a q p / p ∧
    incoming B q p = value B.transfer B.a q p + I * slope B.transfer B.a q p / p := by
  have hi := (B.jost_near q hp).eq_of_nhds
  have ho := (B.jost_near q (neg_ne_zero.mpr hp)).eq_of_nhds
  unfold outgoing incoming
  rw [← hi, ← ho]
  simp only [Barrier.wall, regularWall, ProfilePole.wall, ProfilePole.slope, value, wellD, wellV,
    Barrier.transfer, ProfileBasis.entries, neg_sq, neg_mul, Complex.cos_neg, Complex.sin_neg]
  constructor <;> field_simp [hp] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- The derivative here is in energy, on the branch taking P² to P. -/
theorem incoming_energy_derivative (B : Barrier) (q : ℝ) {p : ℂ}
    (hp : 0 < p.re) (hE : 0 ≤ (p^2).re) (hs : deriv (B.wall q) p ≠ 0) :
    HasDerivAt (fun z => incoming B q (rootEnergy z))
      (I * deriv (B.wall q) p / (2*p)) (p^2) := by
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  have hr : rootEnergy (p^2) = p := by simpa only [rootEnergy, one_div] using Complex.sq_cpow_two_inv hp
  have hd : HasDerivAt (fun z : ℂ => z^2) (2*p) (rootEnergy (p^2)) := by
    rw [hr]
    simpa using hasDerivAt_pow 2 p
  have hinv := HasDerivAt.of_local_left_inverse (rootEnergy_regular hE) hd
    (mul_ne_zero (by norm_num) hn) (Eventually.of_forall (fun z => Twilight.energySqrt_sq z))
  have hJ := ((differentiableAt_of_deriv_ne_zero hs).hasDerivAt.congr_of_eventuallyEq
    (B.jost_near q hn).symm).const_mul I
  rw [← hr] at hJ
  simpa only [incoming, Function.comp_def, div_eq_mul_inv, hr] using hJ.comp (p^2) hinv

/-- At the selected pole the outgoing coefficient times the energy derivative
of the incoming coefficient has a finite, nonzero limit. -/
theorem matched_pole_product (B : Barrier) {P : ℝ → ℂ} (hP : B.GroundPole P) :
    Tendsto (fun q => outgoing B q (P q) *
      deriv (fun z => incoming B q (rootEnergy z)) ((P q)^2)) atTop
      (𝓝 (-I*B.a/(ProfileBox.freq B.a:ℂ))) := by
  obtain ⟨_,_,hmain⟩ := hP.simple
  have he := Complex.continuous_re.continuousAt.tendsto.comp (hP.near.pow 2)
  have hpos : 0 < ((ProfileBox.freq B.a:ℂ)^2).re := by
    rw [← Complex.ofReal_pow]
    exact sq_pos_of_pos (ProfileBox.freq_pos B.well_pos)
  apply (exterior_pole_product B hP).congr'
  filter_upwards [hmain, he.eventually (Ioi_mem_nhds hpos)] with q hq hE
  obtain ⟨_,hp,_,hz,hs,_⟩ := hq
  have hn : P q ≠ 0 := by intro hz; simp [hz] at hp
  have hD := (incoming_energy_derivative B q hp hE.le hs).deriv
  have hwall : wall B.transfer B.a q (P q) = 0 := (div_eq_zero_iff.mp hz).resolve_right hn
  have hZ := sub_eq_zero.mp hwall
  change slope B.transfer B.a q (P q) = I * P q * value B.transfer B.a q (P q) at hZ
  rw [hD, (match_exit B q hn).1, hZ]
  field_simp [hn]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The power of q multiplying the threshold exponential is retained. -/
theorem inverse_threshold_prefactor (B : Barrier) (hU : B.U = fun _ => 1) :
    Tendsto (fun q => q^2 * Real.exp (2*q*B.d) / B.Fzero q^2) atTop
      (𝓝 (4/B.a^2)) := by
  obtain ⟨P,hP⟩ := B.exists_ground_pole
  have hp := ProfileBox.freq_pos B.well_pos
  have hw : 4*(ProfileBox.freq B.a)^3/B.a ≠ 0 := by
    exact (div_pos (mul_pos (by norm_num) (pow_pos hp 3)) B.well_pos).ne'
  have h := ((width_prefactor B hU hP).div hP.width hw).div
    (B.threshold_wall_limit.pow 2) (pow_ne_zero _ B.well_pos.ne')
  convert h.congr' ?_ using 1
  · congr 1
    field_simp [hp.ne',B.well_pos.ne']; ring
  · filter_upwards [hP.width.eventually_ne hw] with q hq
    obtain ⟨hk,hg⟩ := mul_ne_zero_iff.mp hq
    have hK : B.K q ≠ 0 := fun h => hk (by simp [h])
    change (Barrier.Gamma P q * q^2 * Real.exp (2*q*B.d) / (B.K q^2*Barrier.Gamma P q)) / (B.Fzero q/B.K q)^2 = _
    by_cases hf : B.Fzero q = 0
    · simp [hf]
    · field_simp [hK,hg,hf]

/-- The actual source-weighted tail-to-pole ratio for both preparations,
including its polynomial prefactor. -/
theorem prepared_ratio_prefactor (B : Barrier) (hU : B.U = fun _ => 1)
    {vc : ℝ} (hvc : 0 < vc) {P : ℝ → ℂ} {k : ℝ → ℝ} (hP : B.GroundPole P)
    (hk : B.CappedGround vc k) {J : ℝ → ℂ → ℂ}
    (hJ : J ∈ ({B.boxedSource,B.groundSource vc k}:Set (ℝ → ℂ → ℂ))) :
    Tendsto (fun q => (B.tailNorm J q / B.poleNorm P J q) * (q^2*Real.exp (2*q*B.d)))
      atTop (𝓝 (4*B.a/(Real.pi*Real.sqrt (6*Real.pi)))) := by
  have ⟨hA,hD⟩ := B.matched_prefactors hvc hP hk J hJ
  have h := ((hD.mul (width_prefactor B hU hP)).div hA one_ne_zero)
  have hp := ProfileBox.freq_pos B.well_pos
  have hG := hP.width.eventually_ne
    (div_pos (mul_pos (by norm_num) (pow_pos hp 3)) B.well_pos).ne'
  convert h.congr' ?_ using 1
  · congr 1
    simp only [ProfileBox.freq, div_one]
    have hπ := Real.pi_pos
    have hs : Real.sqrt (6*Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hs,B.well_pos.ne',hπ.ne']; ring
  · filter_upwards [hG] with q hq
    have hg := (mul_ne_zero_iff.mp hq).2
    change (B.tailNorm J q/Barrier.Gamma P q *
      (Barrier.Gamma P q*q^2*Real.exp (2*q*B.d)))/B.poleNorm P J q = _
    rw [show B.tailNorm J q/Barrier.Gamma P q * (Barrier.Gamma P q*q^2*Real.exp (2*q*B.d)) =
      B.tailNorm J q*(q^2*Real.exp (2*q*B.d)) by field_simp [hg] ]
    ring

/-- The physical ratio κR/κth is fixed by the bounded pole energy in the
same family. Here q=κth/ℏ and P is the dimensionless model momentum. -/
theorem resonance_momentum_ratio (B : Barrier) {P : ℝ → ℂ} (hP : B.GroundPole P) :
    Tendsto (fun q => Real.sqrt (q^2-((P q)^2).re)/q) atTop (𝓝 1) := by
  have he := Complex.continuous_re.continuousAt.tendsto.comp (hP.near.pow 2)
  simpa only [sub_eq_add_neg] using Square.high_momentum_ratio (fun q => -((P q)^2).re)
    (he.neg.div_atTop (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)))

/-- Identification of the Lambert argument in physical parameters, including
its sign. A, d, and Γ are respectively pole amplitude, tail amplitude, width. -/
theorem lambert_argument {A d Γ : ℝ} (hA : 0 < A) (hd : 0 < d) (hΓ : 0 < Γ) :
    -Real.exp (-Action.balanceData A d Γ/3)/3 = -Γ*(d/A)^(2/3:ℝ)/3 := by
  have harg : 0 < d/A := div_pos hd hA
  rw [Real.rpow_def_of_pos harg]
  have hlog : -Action.balanceData A d Γ/3 = Real.log Γ + Real.log (d/A)*(2/3:ℝ) := by
    simp only [Action.balanceData, Real.log_div hA.ne' hd.ne', Real.log_div hd.ne' hA.ne',
      one_div, Real.log_inv]
    ring
  rw [hlog, Real.exp_add, Real.exp_log hΓ]
  ring

/-- The logarithm of the modulus of the negative Lambert argument costs
ten thirds of the action. -/
theorem lambert_log_scale {S A d Γ : ℝ → ℝ} (hS : Tendsto S atTop atTop)
    (hpos : ∀ᶠ q in atTop, 0 < A q ∧ 0 < d q ∧ 0 < Γ q)
    (hta : Tendsto (fun q => Real.log (A q/d q)/S q) atTop (𝓝 2))
    (hwi : Tendsto (fun q => Real.log (1/Γ q)/S q) atTop (𝓝 2)) :
    Tendsto (fun q => Real.log |-(Γ q)*(d q/A q)^(2/3:ℝ)/3|/S q) atTop (𝓝 (-10/3)) := by
  have h := (Action.balanceData_scale hta hwi).neg.div_const 3
  have h₃ : Tendsto (fun q => Real.log 3/S q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hS
  have H := h.sub h₃
  norm_num at H
  rw [neg_div]
  apply H.congr'
  filter_upwards [hpos] with q hq
  rw [← lambert_argument hq.1 hq.2.1 hq.2.2]
  rw [abs_div,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos (by norm_num : 0 < (3:ℝ)),
    Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  ring

end ABCFormal.PaperSquare
