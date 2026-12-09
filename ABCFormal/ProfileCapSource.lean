import ABCFormal.ProfileWallColumn
import ABCFormal.ProfileModel
import ABCFormal.ProfileCapWeighted
import ABCFormal.ProfileCapConstants
import ABCFormal.ProfileCapExterior
import ABCFormal.ProfileEnergyCap

/-! Physical full-cap source in the free well, the prescribed finite barrier,
and the entire exterior. The threshold-to-resonance overlap ratio is 2. -/
noncomputable section
namespace ABCFormal.ProfileModel.Barrier
open Complex Filter Set MeasureTheory ProfileTransfer ProfileBasis ProfileBox ProfileWall ProfileCap Square
open scoped Interval Topology

variable (B : ProfileModel.Barrier)
def regular := ProfileWall.regular B.finite B.a

def rawCapOverlap (e h : ℝ → ℝ) (q : ℝ) (p : ℂ) : ℂ :=
  sourceOverlap (B.regular q) (B.a+B.d) (p^2) (e q) (h q)

def capMass (e h : ℝ → ℝ) (q : ℝ) : ℝ :=
  (∫ x in (0:ℝ)..(B.a+B.d), ‖(B.regular q).y (e q) x‖^2) +
    ‖(B.regular q).y (e q) (B.a+B.d)‖^2/(2*h q)

def capSource (e h : ℝ → ℝ) (q : ℝ) (p : ℂ) : ℂ :=
  B.rawCapOverlap e h q p / (Real.sqrt (B.capMass e h q):ℂ)

theorem cap_exterior_mass {h : ℝ} (hh : 0<h) (A : ℂ) :
    (∫ y in Ioi (0:ℝ), ‖A*(Real.exp (-(h*y)):ℂ)‖^2)=‖A‖^2/(2*h) := by
  have eq (y : ℝ) : ‖A*(Real.exp (-(h*y)):ℂ)‖^2=‖A‖^2*Real.exp ((-(2*h))*y) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,
      pow_two (Real.exp _),← Real.exp_add]
    congr 2
    ring
  simp_rw [eq]
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -(2*h)<0) 0]
  simp [div_eq_mul_inv]

theorem capMass_pos {e h : ℝ→ℝ} {q : ℝ} (hh : 0<h q)
    (hx : (B.regular q).y (e q) (B.a+B.d)≠0) : 0<B.capMass e h q := by
  apply add_pos_of_nonneg_of_pos
  · exact intervalIntegral.integral_nonneg (add_pos B.well_pos B.width_pos).le (fun x _ => sq_nonneg _)
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) (by positivity)

theorem endpoint_paths {Z : ℝ→ℂ} {z : ℂ} (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun q => (B.regular q).y (Z q) (B.a+B.d)/(c B.finite q B.d:ℂ))
      atTop (𝓝 (well 0 B.a z)) ∧
    Tendsto (fun q => (B.regular q).v (Z q) (B.a+B.d)/(B.K q:ℂ))
      atTop (𝓝 (well 0 B.a z)) := by
  have hg := ProfileEnergy.value_paths B.finite B.width_pos B.nonneg B.full hz
  have hs := ProfileEnergy.four_paths B.width_pos.le
    (ProfilePropagation.neumann_pair (D:=B.d) B.finite) (ProfilePropagation.dirichlet_companion B.finite)
    (fun q x hx => zero_lt_one.trans_le ((positive_monotone B.finite B.nonneg q).1 x hx))
    (fun q => (positive_monotone B.finite B.nonneg q).2.2.1)
    (fun _ hu _ ht hut => ratio_tendsto B.finite B.nonneg B.full hu.1 hut ht.2)
    (ProfileTerminal.terminal_inverse_impedance B.finite B.width_pos B.nonneg B.full)
    (B.K_top.eventually_gt_atTop 0 |>.mono fun _ hv => hv.ne') B.K_top hz
  have hw := (well_analytic 0 B.a z).continuousAt.tendsto.comp hz
  have hwd := (wellD_analytic 0 B.a z).continuousAt.tendsto.comp hz
  constructor
  · have h := (hg.1.mul hw).add (hg.2.mul hwd)
    rw [one_mul,zero_mul,add_zero] at h
    apply h.congr
    intro q
    dsimp only [regular,Function.comp_apply]
    rw [(regular_exit B.finite B.a B.width_pos.le q (Z q)).1]
    ring
  · have h := (hs.2.2.1.mul hw).add (hs.2.2.2.mul hwd)
    rw [one_mul,zero_mul,add_zero] at h
    apply h.congr
    intro q
    dsimp only [regular,Function.comp_apply]
    rw [(regular_exit B.finite B.a B.width_pos.le q (Z q)).2]
    change _ = _/(v B.finite q B.d:ℂ)
    ring

/-- The full normalized cap transform is evaluated at the selected outgoing
pole and at threshold. Its exponentially small exit normalization cancels.
The eventual Robin equation and nonzero exit value are supplied by shooting. -/
theorem normalized_cap_ratio {P : ℝ→ℂ} (hp : B.GroundPole P) {e h : ℝ → ℝ}
    (he : Tendsto (fun q => (e q:ℂ)) atTop (𝓝 ((freq B.a:ℂ)^2)))
    (hh : Tendsto h atTop atTop)
    (hepos : ∀ᶠ q in atTop, 0≤e q)
    (hRobin : ∀ᶠ q in atTop, (B.regular q).v (e q) (B.a+B.d)+
      (h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0)
    (hexit : ∀ᶠ q in atTop, (B.regular q).y (e q) (B.a+B.d)≠0) :
    Tendsto (fun q => ‖B.capSource e h q (P q)‖/‖B.capSource e h q 0‖) atTop (𝓝 (1/2:ℝ)) := by
  have hab := B.well_pos
  have hfreq := freq_pos hab
  let E := (freq B.a:ℂ)^2
  have hE : E≠0 := pow_ne_zero _ (ofReal_ne_zero.mpr hfreq.ne')
  have d := (free_ground_derivative hab).2
  change deriv (well 0 B.a) E = -(B.a:ℂ)/(2*E) at d
  have hder : deriv (well 0 B.a) E ≠0 := by
    rw [d]
    exact div_ne_zero
      (neg_ne_zero.mpr (ofReal_ne_zero.mpr hab.ne')) (mul_ne_zero (by norm_num) hE)
  have hneq : ∀ᶠ q in atTop, (P q)^2 ≠ (e q:ℂ) := by
    obtain ⟨r,hr,hp'⟩ := hp.simple
    filter_upwards [hp'] with q hq
    intro hz
    have H := congrArg Complex.im hz
    rw [pow_two,Complex.mul_im,Complex.ofReal_im] at H
    nlinarith [mul_neg_of_pos_of_neg hq.2.1 hq.2.2.1]
  have H := column_overlap_ratio (p:=fun q => (P q)^2) B.regular (U:=univ)
    (add_pos B.well_pos B.width_pos).le isOpen_univ (mem_univ _) (mem_univ _) hE hder
    (B.K_top.eventually_gt_atTop 0)
    (Eventually.of_forall fun q => zero_lt_one.trans_le ((positive_monotone B.finite B.nonneg q).1 B.d
      (right_mem_Icc.mpr B.width_pos.le)))
    hh (hp.near.pow 2) he hneq hepos (fun q z => (regular_wall B.finite hab q z).1)
    hRobin hexit (fun _ _ _ hZ => (B.endpoint_paths hZ).2) (fun _ _ _ hZ => (B.endpoint_paths hZ).1)
  change Tendsto _ _ (𝓝 ((well 0 B.a 0/(0-E))/deriv (well 0 B.a) E)) at H
  have rat : (well 0 B.a 0/(0-E))/deriv (well 0 B.a) E=2 := free_overlap_ratio hab
  rw [rat] at H
  have h2 := H.norm.inv₀ (by norm_num : ‖(2:ℂ)‖≠0)
  norm_num at h2
  apply h2.congr'
  filter_upwards [hexit,hh.eventually_gt_atTop 0] with q hx hh
  have hm := (Real.sqrt_pos.mpr (B.capMass_pos hh hx)).ne'
  simp only [capSource,rawCapOverlap,zero_pow (by decide : (2:ℕ)≠0),norm_div,
    div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr (ofReal_ne_zero.mpr hm))]

end ABCFormal.ProfileModel.Barrier
