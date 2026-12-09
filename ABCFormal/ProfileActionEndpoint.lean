import ABCFormal.ProfileBoxResidue
import ABCFormal.ProfileBasis
import ABCFormal.CapSpectrum
import ABCFormal.SquareEntire

/-! Matched barrier Green kernel and its boxed-source threshold coefficient.
The barrier columns may have a jump in their second spatial derivative. -/
noncomputable section
namespace ABCFormal.ProfileEndpoint
open Set Complex Filter MeasureTheory ProfileTransfer ProfileBox Square
open scoped Topology Interval
variable {V : ℝ→ℝ} (f g : Column V)

def exitY (a d : ℝ) (z : ℂ) := f.y z d*well 0 a z + g.y z d*wellD 0 a z
def exitD (a d : ℝ) (z : ℂ) := f.v z d*well 0 a z + g.v z d*wellD 0 a z
def delta (a d : ℝ) (z : ℂ) := exitD f g a d z ^ 2 + z * exitY f g a d z ^ 2
def jost (a d : ℝ) (p : ℂ) := exitD f g a d (p^2)-I*p*exitY f g a d (p^2)
def slope (a d : ℝ) (p : ℂ) := p*Complex.sin (p*a)*(g.v (p^2) d-I*p*g.y (p^2) d)+
  Complex.cos (p*a)*(I*p*f.y (p^2) d-f.v (p^2) d)

def projection (a : ℝ) (z : ℂ) := ∫ x : ℝ in (0:ℝ)..a, well 0 x z*(box a x:ℂ)
def density (a d x : ℝ) (z : ℂ) := well 0 x z * projection a z /
    ((Real.pi:ℂ)*delta f g a d z)

theorem mode_energy (p : ℂ) (x : ℝ) : well 0 x (p^2)=mode p x := by
  by_cases hp : p=0
  · simp [hp,mode_zero,well_zero,Square.h]
  rw [Square.well_eq_sin (k:=p) (by simp) hp,mode_eq hp]

theorem cosine_energy (p : ℂ) (x : ℝ) : wellD 0 x (p^2)=cos (p*x) := by
  have h : (p*I)^2 = (0:ℂ)^2-p^2 := by rw [mul_pow,Complex.I_sq]; ring
  simp only [wellD,Complex.ofReal_zero,Twilight.energyBarrierCosine_eq _ h]
  rw [show p*I*(x:ℂ)=(p*x)*I by ring,Complex.cosh_mul_I]

theorem projection_sq (a : ℝ) (p : ℂ) : projection a (p^2) = overlap a p := by
  simp only [projection,overlap,mode_energy]

theorem well_projection_analytic {a : ℝ} (ha : 0 ≤ a) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (z : ℂ) :
    AnalyticAt ℂ (fun q => ∫ x : ℝ in (0:ℝ)..a, well 0 x q * (φ x : ℂ)) z := by
  let G := fun w x => well 0 x w * (φ x : ℂ)
  have hc : Continuous (fun t : ℂ × ℝ => G t.1 t.2) := (CapWave.well_joint 0).1.mul
    ((Complex.continuous_ofReal.comp hφ).comp continuous_snd)
  exact analytic_integral_positive (f := G) hc
    (fun x w => (Square.well_analytic 0 x w).mul analyticAt_const) z ha

theorem projection_analytic {a : ℝ} (ha : 0≤a) (z : ℂ) : AnalyticAt ℂ (projection a) z :=
  well_projection_analytic ha (box a) (continuous_box a) z

theorem delta_analytic (a d : ℝ) (z : ℂ) : AnalyticAt ℂ (delta f g a d) z := by
  have hu := ((f.ay d z).mul (Square.well_analytic 0 a z)).add ((g.ay d z).mul (Square.wellD_analytic 0 a z))
  have hv := ((f.av d z).mul (Square.well_analytic 0 a z)).add ((g.av d z).mul (Square.wellD_analytic 0 a z))
  exact (hv.pow 2).add (analyticAt_id.mul (hu.pow 2))

theorem pair (a d : ℝ) (p : ℂ) : jost f g a d p*jost f g a d (-p)=delta f g a d (p^2) := by
  simp only [jost,delta,neg_sq,mul_neg,neg_mul,sub_neg_eq_add]
  linear_combination (norm:=ring) -(p*exitY f g a d (p^2))^2 * Complex.I_sq

theorem jost_zero (a d : ℝ) : jost f g a d 0 = f.v 0 d*a + g.v 0 d := by
  simp [jost,exitD,well_zero,wellD_zero,Square.h]

private theorem mode_neg (p : ℂ) (x : ℝ) : mode (-p) x=mode p x := by
  rw [← mode_energy,neg_sq,mode_energy]

private theorem overlap_neg (a : ℝ) (p : ℂ) : overlap a (-p)=overlap a p := by
  rw [← projection_sq,neg_sq,projection_sq]

private theorem regularPart_neg (a x : ℝ) (p : ℂ) : regularPart a x (-p)=regularPart a x p := by
  simp only [regularPart, mode_neg,neg_mul,Complex.cos_neg]

theorem slope_wedge (a d : ℝ) (p : ℂ)
    (hdet : f.y (p^2) d*g.v (p^2) d-g.y (p^2) d*f.v (p^2) d=1) :
    slope f g a d p*jost f g a d (-p)-slope f g a d (-p)*jost f g a d p=2*I*p := by
  have hsin : p*mode p a=sin (p*(a:ℂ)) := by
    by_cases h : p=0
    · simp [h]
    · rw [mode_eq h]; field_simp
  have hfree : (p*mode p a)^2+cos (p*a)^2=1 := by rw [hsin,Complex.sin_sq_add_cos_sq]
  dsimp [slope,jost,exitD,exitY]
  simp only [neg_sq,neg_mul,mul_neg,neg_neg,Complex.sin_neg,Complex.cos_neg,mode_energy,cosine_energy]
  rw [← hsin]
  linear_combination (norm:=ring) (2*I*p*((p*mode p a)^2+cos (p*a)^2))*hdet + 2*I*p*hfree

/-- A sign-sensitive Wronskian identity at the two boundary values gives the
actual jump, after integration against the boxed first sine. -/
theorem green_jump (a d x : ℝ) (p : ℂ)
    (hdet : f.y (p^2) d*g.v (p^2) d-g.y (p^2) d*f.v (p^2) d=1)
    (hne : delta f g a d (p^2) ≠ 0) :
    (green a x (jost f g a d) (slope f g a d) p -
      green a x (jost f g a d) (slope f g a d) (-p))/(2*(Real.pi:ℂ)*I) =
      p*density f g a d x (p^2) := by
  have hpair := pair f g a d p
  obtain ⟨hp,hm⟩ := mul_ne_zero_iff.mp (hpair ▸ hne)
  let F := jost f g a d
  let H := slope f g a d
  have hw : H p*F (-p)-H (-p)*F p=2*I*p := slope_wedge f g a d p hdet
  rw [green_split,green_split,regularPart_neg,mode_neg,overlap_neg,
    density,mode_energy,projection_sq,← hpair]
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change _ = p*(mode p x*overlap a p/((Real.pi:ℂ)*(F p*F (-p))))
  change F p≠0 at hp
  change F (-p)≠0 at hm
  change ((F p*_+H p*_*_)/F p - (F (-p)*_+H (-p)*_*_)/F (-p))/_=_
  field_simp [hp,hm,hπ,Complex.I_ne_zero]
  linear_combination (mode p x * overlap a p) * hw

theorem density_zero (a d x : ℝ) : density f g a d x 0 =
    (x:ℂ)*overlap a 0/((Real.pi:ℂ)*(jost f g a d 0)^2) := by
  have hh := pair f g a d 0
  have ho := projection_sq a 0
  simp at hh ho
  simp [density,well_zero,Square.h,ho,← hh,pow_two]

/-- Fixed-q real-energy endpoint asymptotic for the actual matched,
boxed-source multiplier, at every interior observation point. -/
theorem boxed_endpoint {a : ℝ} (ha : 0<a) (d : ℝ) {x : ℝ} (hx : 0<x)
    (hF : jost f g a d 0≠0) :
    fourierLead (density f g a d x 0)≠0 ∧ ∃ ε : ℝ, 0<ε ∧ ∀ L : ℝ, 0<L → L≤ε →
      Tendsto (fun t:ℝ => t^(3/2:ℝ) • windowFourier (density f g a d x) L t)
        atTop (𝓝 (fourierLead (density f g a d x 0))) := by
  have hp : overlap a 0≠0 := by intro hh; simpa [hh] using overlap_zero_pos ha
  have hd : delta f g a d 0≠0 := by
    have hh := pair f g a d 0
    simp only [neg_zero,zero_pow (by decide : (2:ℕ)≠0)] at hh
    rw [← hh]; exact mul_ne_zero hF hF
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨(fourierLead_ne_zero_iff _).mpr ?_,fourier_analytic_endpoint ?_⟩
  · rw [density_zero]
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hp)
      (mul_ne_zero hπ (pow_ne_zero _ hF))
  · exact ((Square.well_analytic 0 x 0).mul (projection_analytic ha.le 0)).div
      (analyticAt_const.mul (delta_analytic f g a d 0)) (mul_ne_zero hπ hd)

/-- For the full barrier Cauchy basis the Wronskian hypothesis of the jump
is automatic, irrespective of interfaces inside the barrier. -/
theorem physical_jump {a d : ℝ} (hd : 0≤d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (x : ℝ) (p : ℂ) (hne : delta f g a d (p^2)≠0) :
    (green a x (jost f g a d) (slope f g a d) p -
      green a x (jost f g a d) (slope f g a d) (-p))/(2*(Real.pi:ℂ)*I) =
      p*density f g a d x (p^2) := by
  apply green_jump f g a d x p _ hne
  simpa [ProfileBasis.wedge, ProfileBasis.state,(hf _).1,(hf _).2,(hg _).1,(hg _).2,mul_comm]
    using ProfileBasis.wedge_constant (ProfileBasis.state f (p^2)) (ProfileBasis.state g (p^2)) hd

/-- The same outgoing denominator is used in the momentum residue and the
regular energy density. At p=0 its removable extension is 'jost_zero'. -/
theorem regularWall_eq {V : ℝ→ℝ→ℝ} (f g : ∀ q, Column (V q)) (d a q : ℝ)
    {p : ℂ} (hp : p≠0) :
    ProfilePole.regularWall (ProfileBasis.entries f g d) a q p=jost (f q) (g q) a d p := by
  simp only [ProfilePole.regularWall, ProfilePole.wall, ProfilePole.slope,ProfilePole.value,
    ProfilePole.wellV,ProfilePole.wellD,ProfileBasis.entries,jost,exitD,exitY,
    mode_energy,cosine_energy,mode_eq hp]
  field_simp

/-- Norm of the observable threshold vector on the free well for any
source projection J and any wall-normalized Jost value F. -/
theorem threshold_size {a : ℝ} (J F : ℂ) :
    Real.sqrt (∫ x : ℝ in (0:ℝ)..a,
      ‖fourierLead ((x:ℂ)*J/((Real.pi:ℂ)*F^2))‖^2) =
      size a 0 * ‖J‖ / (2*Real.sqrt Real.pi*‖F‖^2) := by
  let c := ‖J‖/(2*Real.sqrt Real.pi*‖F‖^2)
  have hc : 0≤c := by dsimp [c];positivity
  have hπ := Real.pi_pos
  have hs := Real.sqrt_pos.mpr hπ
  have he (x : ℝ) : ‖fourierLead ((x:ℂ)*J/((Real.pi:ℂ)*F^2))‖ =
      c*‖mode 0 x‖ := by
    rw [fourierLead_phase,norm_mul,Complex.norm_exp,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤Real.sqrt Real.pi/2),
      norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg hπ.le]
    have phase : (-(3*(Real.pi:ℂ)/4)*I).re=0 := by simp [Complex.mul_re]
    rw [phase,Real.exp_zero,one_mul,mode_zero]
    by_cases hF : F=0
    · simp [c,hF]
    dsimp [c]
    have hFn := norm_ne_zero_iff.mpr hF
    field_simp [hs.ne',hπ.ne',hFn]
    linear_combination (‖(x : ℂ)‖ * ‖J‖) * (Real.sq_sqrt hπ.le)
  simp only [he,mul_pow,intervalIntegral.integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]
  change c*size a 0=_
  dsimp [c]
  ring

theorem boxed_threshold_size (a d : ℝ) :
    Real.sqrt (∫ x : ℝ in (0:ℝ)..a, ‖fourierLead (density f g a d x 0)‖^2) =
      size a 0 * ‖overlap a 0‖ /(2*Real.sqrt Real.pi*‖jost f g a d 0‖^2) := by
  simp only [density_zero]
  exact threshold_size ..

end ABCFormal.ProfileEndpoint
