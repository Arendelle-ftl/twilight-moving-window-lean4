import Twilight.BarrierMass
import Twilight.WellMass
import ABCFormal.SquareCut

/-! Exact flux and thick-height width of an Appendix B outgoing zero.
The spectral parameters are the well momentum k, the exterior momentum p,
and the barrier exponent K. At offset -s² the dispersion is p²=k²+s².
The height parameter β is measured from the exterior threshold. -/
noncomputable section
namespace ABCFormal.OffsetPole

open Twilight Filter MeasureTheory Set
open scoped Topology

/-- Value at x=0 of the solution with outer value 1 and outgoing slope i p. -/
def denominator (k p K L : ℂ) : ℂ :=
  originValue k (interfaceValue p K L) (interfaceSlope p K L)

def innerSlope (k p K L : ℂ) : ℂ :=
  originSlope k (interfaceValue p K L) (interfaceSlope p K L)

/-- At a Dirichlet zero the well solution is a multiple of the regular solution. -/
def wellMass (k p K : ℂ) (L : ℝ) : ℝ :=
  ∫ x : ℝ in (0)..1, Complex.normSq (innerSlope k p K L * wellRegular k x)

theorem interface_match {k p K L : ℂ} (hzero : denominator k p K L = 0) :
    innerSlope k p K L * sineQuotient k = interfaceValue p K L ∧
    innerSlope k p K L * Complex.cos k = interfaceSlope p K L := by
  set U := interfaceValue p K L
  set V := interfaceSlope p K L
  change originValue k U V = 0 at hzero
  change originSlope k U V * sineQuotient k = U ∧ originSlope k U V * Complex.cos k = V
  have hdet := free_transfer_identity k
  unfold originValue at hzero
  unfold originSlope
  constructor
  · linear_combination U * hdet - Complex.cos k * hzero
  · linear_combination V * hdet + (k * Complex.sin k) * hzero

theorem wellMass_nonneg (k p K : ℂ) (L : ℝ) : 0 ≤ wellMass k p K L :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => Complex.normSq_nonneg _)

/-- Exact width identity in the shifted-energy parametrization. There are
no estimates in this identity. The exterior term contains Re p. -/
theorem width_mass {s β L : ℝ} {k p K : ℂ}
    (hp : p^2 = k^2 + (s:ℂ)^2) (hK : K^2 = (β:ℂ)^2 - p^2)
    (hzero : denominator k p K L = 0) :
    outgoingEnergyWidth k * (wellMass k p K L + outgoingBarrierMass p K L) = 2 * p.re := by
  let c := innerSlope k p K L
  let f : ℝ → ℂ := fun x => c * wellRegular k x
  let g : ℝ → ℂ := fun x => c * Complex.cos (k * x)
  have hf (x : ℝ) : HasDerivAt f (g x) x :=
    ((hasDerivAt_wellRegular k (x:ℂ)).const_mul c).comp_ofReal
  have hg (x : ℝ) : HasDerivAt g (-(k^2) * f x) x := by
    have h := ((((hasDerivAt_id (x:ℂ)).const_mul k).ccos).const_mul c).comp_ofReal
    apply h.congr_deriv
    simp only [f, id_eq, mul_one]
    linear_combination (c*k) * (k_mul_wellRegular k (x:ℂ))
  have hw := spatialCurrent_integral hf hg 0 1
  have hb := spatialCurrent_integral
    (fun x : ℝ => (hasDerivAt_barrierJost p K (L:ℂ) (x:ℂ)).comp_ofReal)
    (fun x : ℝ => (hasDerivAt_barrierJostSlope p K (L:ℂ) (x:ℂ)).comp_ofReal)
    1 (1+L)
  have hi : (K^2).im = -(k^2).im := by
    rw [hK, hp, Complex.sub_im, Complex.add_im]
    simp [pow_two, Complex.mul_im]
  obtain ⟨hU,hV⟩ := interface_match hzero
  simp only [f,g,c,Complex.ofReal_zero,Complex.ofReal_one,wellRegular_zero,wellRegular_one,
    mul_zero,zero_mul,mul_one,Complex.cos_zero,hU,hV,spatialCurrent,star_zero,Complex.zero_im,
    sub_zero,Complex.neg_im] at hw
  have he : ((1+L:ℝ):ℂ) = 1+(L:ℂ) := by push_cast; rfl
  rw [he, barrierJost_outerEdge, barrierJostSlope_outerEdge] at hb
  simp only [Complex.ofReal_one, barrierJost_one, barrierJostSlope_one,
    spatialCurrent, star_one, one_mul, Complex.I_mul_im, hi] at hb
  change -(k^2).im * wellMass k p K L = _ at hw
  change -(k^2).im * outgoingBarrierMass p K L = _ at hb
  unfold outgoingEnergyWidth
  linarith

theorem width_pos {s β L : ℝ} {k p K : ℂ}
    (hL : 0 ≤ L) (hre : 0 < p.re)
    (hp : p^2 = k^2 + (s:ℂ)^2) (hK : K^2 = (β:ℂ)^2 - p^2)
    (hz : denominator k p K L = 0) : 0 < outgoingEnergyWidth k := by
  have hflux := width_mass hp hK hz
  have hb : 0 ≤ outgoingBarrierMass p K L := intervalIntegral.integral_nonneg
    (by linarith) (fun _ _ => Complex.normSq_nonneg _)
  have hnon := add_nonneg (wellMass_nonneg k p K L) hb
  by_contra! hn
  have := mul_nonpos_of_nonpos_of_nonneg hn hnon
  linarith

theorem wellMass_sine {k : ℂ} (hk : k ≠ 0) (p K : ℂ) (L : ℝ) :
    wellMass k p K L = Complex.normSq (innerSlope k p K L / k) * wellSineMass k := by
  unfold wellMass wellSineMass
  simp only [wellRegular, ite_eq_right hk]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Complex.normSq_mul, Complex.normSq_div]
  ring

private theorem slope_identity (p K L : ℂ) :
    interfaceSlope p K L = -K * interfaceValue p K L + (K + Complex.I*p)*Complex.exp (-(K*L)) := by
  by_cases hK : K = 0
  · simp [hK, interfaceSlope, interfaceValue]
  · simp only [interfaceSlope, interfaceValue, sinhOverK, ite_eq_right hK, Complex.cosh, Complex.sinh]
    field_simp [hK]
    ring

private theorem normalized_slope {p : ℝ → ℂ} {p₀ : ℂ} {L : ℝ}
    (hL : 0 < L) (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun b : ℝ => Complex.exp (-(b:ℂ)*(L:ℂ)) *
      interfaceSlope (p b) (rightBarrierRoot b (p b)) L / (b:ℂ)) atTop (𝓝 (-(1/2):ℂ)) := by
  let K := fun b => rightBarrierRoot b (p b)
  have hK := tendsto_rightBarrierRoot_ratio hp
  have hV := tendsto_normalized_interfaceValue hp hL
  have hIP : Tendsto (fun b : ℝ => Complex.I * p b / (b:ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hp.const_mul Complex.I).mul tendsto_complex_inv_height
  have he₁ : Tendsto (fun b : ℝ => Complex.exp ((K b - b)*(L:ℂ))) atTop (𝓝 1) := by
    simpa [K,Function.comp_def] using (Complex.continuous_exp.tendsto _).comp ((tendsto_rightBarrierRoot_gap hp).mul_const (L:ℂ))
  have he₂ := tendsto_rightBarrierRoot_exp_neg hp hL
  have hh := (hK.neg.mul hV).add ((hK.add hIP).mul (he₁.mul he₂))
  norm_num at hh
  apply hh.congr
  intro b
  change _ = Complex.exp _ * interfaceSlope (p b) (K b) L / _
  rw [slope_identity, ← Complex.exp_add]
  have he : (K b - b)*(L:ℂ) + -(2*rightBarrierRoot b (p b)*(L:ℂ)) =
      -(b:ℂ)*(L:ℂ) + -(K b * (L:ℂ)) := by dsimp [K]; ring
  rw [he, Complex.exp_add]
  dsimp only [K]
  simp only [neg_mul]
  ring

private theorem normalized_innerSlope {p k : ℝ → ℂ} {p₀ : ℂ} {L : ℝ}
    (hL : 0 < L) (hp : Tendsto p atTop (𝓝 p₀)) (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ))) :
    Tendsto (fun b : ℝ => Complex.exp (-(b:ℂ)*(L:ℂ)) *
      innerSlope (k b) (p b) (rightBarrierRoot b (p b)) L / (b:ℂ)) atTop (𝓝 (1/2:ℂ)) := by
  have hs := (Complex.continuous_sin.tendsto _).comp hk
  have hc := (Complex.continuous_cos.tendsto _).comp hk
  have hh := ((tendsto_normalized_interfaceValue hp hL).mul
    ((hk.mul hs).mul tendsto_complex_inv_height)).add ((normalized_slope hL hp).mul hc)
  rw [← Complex.ofReal_cos, Real.cos_pi] at hh
  norm_num at hh
  apply hh.congr
  intro b
  dsimp [innerSlope, originSlope]
  ring_nf

private theorem normalized_wellMass {p k : ℝ → ℂ} {p₀ : ℂ} {L : ℝ}
    (hL : 0 < L) (hp : Tendsto p atTop (𝓝 p₀)) (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ))) :
    Tendsto (fun b : ℝ => (b⁻¹)^2 * Real.exp (-2*b*L) *
      wellMass (k b) (p b) (rightBarrierRoot b (p b)) L) atTop (𝓝 (1/(8*Real.pi^2))) := by
  have hk₀ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hratio := (normalized_innerSlope hL hp hk).div hk hk₀
  have hsin : Tendsto (fun b => wellSineMass (k b)) atTop (𝓝 (1/2 : ℝ)) := by
    simpa only [wellSineMass_pi,Function.comp_def] using (continuous_wellSineMass.tendsto _).comp hk
  have hh := ((Complex.continuous_normSq.tendsto _).comp hratio).mul hsin
  have hcon : Complex.normSq ((1/2 : ℂ)/(Real.pi:ℂ))*(1/2:ℝ) = 1/(8*Real.pi^2) := by
    rw [Complex.normSq_div, Complex.normSq_ofReal]
    norm_num
    ring
  rw [hcon] at hh
  apply hh.congr'
  filter_upwards [hk.eventually_ne hk₀] with b hb
  have he : Complex.normSq (Complex.exp (-(b:ℂ)*(L:ℂ))) = Real.exp (-2*b*L) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.normSq_ofReal,
      ← Real.exp_add]
    congr 1
    ring
  rw [wellMass_sine hb]
  dsimp
  rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_mul, he, Complex.normSq_ofReal,
    Complex.normSq_div]
  ring

/-- The width follows from the outgoing equation and convergence of the first
root. No input on its imaginary part, width, or mass is assumed. -/
theorem first_width_rescaled {s L P : ℝ} {k p : ℝ → ℂ} (hL : 0 < L)
    (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ))) (hp : Tendsto p atTop (𝓝 (P:ℂ)))
    (hdisp : ∀ᶠ b in atTop, p b ^ 2 = k b ^ 2 + (s:ℂ)^2)
    (hzero : ∀ᶠ b in atTop, denominator (k b) (p b) (rightBarrierRoot b (p b)) L = 0) :
    Tendsto (fun b : ℝ => outgoingEnergyWidth (k b)*b^2*Real.exp (2*b*L))
      atTop (𝓝 (16*Real.pi^2*P)) := by
  let M := fun b : ℝ => wellMass (k b) (p b) (rightBarrierRoot b (p b)) L +
    outgoingBarrierMass (p b) (rightBarrierRoot b (p b)) L
  have hm : Tendsto (fun b : ℝ => (b⁻¹)^2*Real.exp (-2*b*L)*M b) atTop (𝓝 (1/(8*Real.pi^2))) := by
    simpa only [M, mul_add, add_zero] using (normalized_wellMass hL hp hk).add
      (tendsto_normalized_outgoingBarrierMass hL hp)
  have hmass : (0:ℝ) < 1/(8*Real.pi^2) := by positivity
  have hh := ((Complex.continuous_re.tendsto _).comp hp).const_mul 2
  have hz := hh.div hm hmass.ne'
  have hconst : 2*(P:ℂ).re / (1/(8*Real.pi^2)) = 16*Real.pi^2*P := by
    simp only [Complex.ofReal_re]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hconst] at hz
  apply hz.congr'
  filter_upwards [hdisp,hzero,hm.eventually_ne hmass.ne',eventually_gt_atTop (0:ℝ)] with b hd he hnon hb
  have hflux := width_mass hd (rightBarrierRoot_sq b (p b)) he
  change outgoingEnergyWidth (k b)*M b = _ at hflux
  change 2*(p b).re / ((b⁻¹)^2*Real.exp (-2*b*L)*M b) = _
  rw [← hflux, show -2*b*L = -(2*b*L) by ring, Real.exp_neg]
  have hM : M b ≠ 0 := fun h => hnon (by rw [h,mul_zero])
  field_simp [hb.ne', hM, (Real.exp_pos (2*b*L)).ne']

/-- Actual offset-pole width and local threshold tail together give coefficient
ten once the pole vector observed in the well retains nonzero finite weight. -/
theorem first_twilight_of_matching {s L N A P : ℝ} {k p : ℝ → ℂ} {a : ℝ → ℝ}
    (hs : 0 ≤ s) (hL : 0 < L) (hN : 0 < N) (hA : 0 < A) (hP : 0 < P)
    (ha : Tendsto a atTop (𝓝 A)) (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ)))
    (hp : Tendsto p atTop (𝓝 (P:ℂ)))
    (hdisp : ∀ᶠ b in atTop, p b ^ 2 = k b ^ 2 + (s:ℂ)^2)
    (hzero : ∀ᶠ b in atTop, denominator (k b) (p b) (rightBarrierRoot b (p b)) L = 0) :
    Tendsto (fun b : ℝ => Action.lateRoot (Action.balanceData (a b) (Square.tail s b L N)
      (outgoingEnergyWidth (k b))) / (b*L)) atTop (𝓝 10) := by
  apply Square.height_envelope_of_pole_data hs hL hN hA ha
  apply Square.log_tail_of_product (N:=2) (c:=16*Real.pi^2*P) (by positivity)
  · have hre := (Complex.continuous_re.tendsto _).comp hp
    filter_upwards [hre.eventually (Ioi_mem_nhds (show 0 < (P:ℂ).re from hP)),hdisp,hzero]
      with b hb hd hz
    exact width_pos hL.le hb hd (rightBarrierRoot_sq b (p b)) hz
  · simpa only [mul_comm L, mul_assoc] using first_width_rescaled hL hk hp hdisp hzero

end ABCFormal.OffsetPole
