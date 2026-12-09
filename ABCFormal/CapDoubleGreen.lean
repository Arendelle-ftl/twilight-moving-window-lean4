import ABCFormal.CapScalarResult

/-! Both spatial integrations in the rectangular cap survival density.
Each spatial variable runs through the well, the barrier and the entire
free exterior. The comparison uses the canonical Dirichlet and companion
solutions in each region, with the outgoing terminal logarithmic slope. -/
noncomputable section
namespace ABCFormal.CapWave
open Set Filter MeasureTheory Complex Twilight Square
open scoped Topology Interval

/-- Local spatial coordinates in the well, barrier and exterior, respectively. -/
inductive CapSite where
  | well (x : ℝ)
  | barrier (x : ℝ)
  | exterior (x : ℝ)

def CapSite.position (L : ℝ) : CapSite → ℝ
  | .well x => x
  | .barrier x => 1+x
  | .exterior x => 1+L+x

def spatialCapPairing (L a K : ℝ) (f : CapSite→ℂ) : ℂ :=
  (∫ x : ℝ in (0)..1, f (.well x)*(Real.sin (a*x):ℂ))+
  (∫ x : ℝ in (0)..L, f (.barrier x)*((Real.sin a*Real.exp (-(K*x)):ℝ):ℂ))+
  (∫ x : ℝ in Ioi 0, f (.exterior x)*((Real.sin a*Real.exp (-(K*L))*Real.exp (-(K*x)):ℝ):ℂ))

private theorem cap_pairing_mul (L a K : ℝ) (w : ℂ) (f : CapSite→ℂ) :
    spatialCapPairing L a K (fun x => w*f x) = w*spatialCapPairing L a K f := by
  simp only [spatialCapPairing,mul_assoc,intervalIntegral.integral_const_mul,integral_const_mul,mul_add]

def capRegularWave (s b L : ℝ) (z : ℂ) : CapSite→ℂ
  | .well x => well s x z
  | .barrier x => U s b x z
  | .exterior x => U s b L z*energyBarrierCosine x (-z)+V s b L z*energyBarrierSine x (-z)

def capCompanionWave (s b L : ℝ) (z : ℂ) : CapSite→ℂ
  | .well x => wellD s x z
  | .barrier x => Uc s b x z
  | .exterior x => Uc s b L z*energyBarrierCosine x (-z)+Vc s b L z*energyBarrierSine x (-z)

/-- Ordered canonical Green kernel at energy z and terminal exterior
momentum p. The companion plus m times the regular mode is outgoing. -/
def capGreen (s b L : ℝ) (z p : ℂ) (x y : CapSite) : ℂ :=
  let u := capRegularWave s b L z
  let f := fun X => capCompanionWave s b L z X+outgoingSlope s b L z p*u X
  if x.position L≤y.position L then u x*f y else u y*f x

/-- The double integral of the normalized full cap against the sheet jump. -/
def capDoubleGreenJump (s b L a K : ℝ) (p : ℂ) : ℂ :=
  spatialCapPairing L a K (fun x => spatialCapPairing L a K (fun y =>
    capGreen s b L (p^2) p x y-capGreen s b L (p^2) (-p) x y))/
      (Real.sqrt (capNormSq a K):ℂ)^2

/-- Every positive physical energy, and also its regular continuation with
|Im p|<K, has exactly the full three-region survival density. -/
theorem cap_double_green_density {p : ℂ} (s b L a K : ℝ) (hp : p≠0)
    (hd : |p.im|<K) (hn : delta s b L (p^2)≠0) :
    capDoubleGreenJump s b L a K p =
      2*(Real.pi:ℂ)*I*p*capSurvivalFactor s b L a K (p^2) := by
  let z := p^2
  let u := capRegularWave s b L z
  let d := outgoingSlope s b L z p-outgoingSlope s b L z (-p)
  have hdet := determinant_pair s b L (show p^2=z from rfl)
  have hnd := mul_ne_zero_iff.mp (hdet ▸ hn)
  have hm : d=2*I*p/delta s b L z := by
    dsimp only [d,outgoingSlope]
    simp only [mul_neg,neg_mul,sub_neg_eq_add]
    rw [div_sub_div _ _ hnd.1 hnd.2,hdet]
    congr 1;linear_combination (2*I*p)*exit_wronskian s b L z
  have he (x y : CapSite) :
      capGreen s b L z p x y-capGreen s b L z (-p) x y=(d*u x)*u y := by
    unfold capGreen
    dsimp only [d,u]
    split <;> ring
  have hs : spatialCapPairing L a K u=capSpectrum s b L a K z := (capSpectrum_spatial hp s b L a K hd).symm
  change spatialCapPairing L a K (fun x => spatialCapPairing L a K
    (fun y => capGreen s b L z p x y-capGreen s b L z (-p) x y))/_=_
  simp_rw [he,cap_pairing_mul]
  have houter : (fun x => d*u x*spatialCapPairing L a K u) =
      (fun x => (d*spatialCapPairing L a K u)*u x) := by funext x;ring
  rw [houter,cap_pairing_mul,hs,hm]
  unfold capSurvivalFactor
  change _=2*(Real.pi:ℂ)*I*p*(capSpectrum s b L a K z^2/((Real.pi:ℂ)*delta s b L z*_))
  by_cases h : (Real.sqrt (capNormSq a K):ℂ)=0
  · simp [h]
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : delta s b L z ≠ 0 := hn
  field_simp [h,hπ,hz]

theorem cap_double_green_positive {s b L K : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (hK : 0<K) (a : ℝ) {p : ℝ} (hp : 0<p) :
    capDoubleGreenJump s b L a K p = 2*(Real.pi:ℂ)*I*(p:ℂ)*capSurvivalFactor s b L a K ((p:ℂ)^2) := by
  apply cap_double_green_density _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hp.ne') (by simpa using hK)
  simpa only [Complex.ofReal_pow] using delta_ne_real hs hb hL (sq_nonneg p)

end ABCFormal.CapWave
