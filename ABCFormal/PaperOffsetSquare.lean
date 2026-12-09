import ABCFormal.ProfileIdentification
import ABCFormal.CapSpectrumIdentity

/-! The zero-energy columns used by the general profile theorem agree with the
elementary square-barrier columns. These identities also identify its width
constant for arbitrary well and barrier lengths. -/
noncomputable section

namespace ABCFormal.PaperSquare
open Filter Set ProfileBasis ProfileTransfer ProfileModel
open scoped Topology

private def sineState (q : ℝ) : State (fun _ => q^2 * (1:ℝ)) 0 where
  y x := Square.well q x 0
  v x := Square.wellD q x 0
  cy := continuous_iff_continuousAt.mpr fun x =>
    ((CapWave.rectangular_regular_ode q 0 0 x).1.1).continuousAt
  cv := continuous_iff_continuousAt.mpr fun x =>
    ((CapWave.rectangular_regular_ode q 0 0 x).1.2).continuousAt
  dy x := ((CapWave.rectangular_regular_ode q 0 0 x).1.1).hasDerivWithinAt
  dv x := by simpa using ((CapWave.rectangular_regular_ode q 0 0 x).1.2).hasDerivWithinAt

private def cosineState (q : ℝ) : State (fun _ => q^2 * (1:ℝ)) 0 where
  y x := Square.wellD q x 0
  v x := (q:ℂ)^2 * Square.well q x 0
  cy := (sineState q).cv
  cv := continuous_const.mul (sineState q).cy
  dy x := by simpa using ((CapWave.rectangular_regular_ode q 0 0 x).1.2).hasDerivWithinAt
  dv x := by simpa using
    (((CapWave.rectangular_regular_ode q 0 0 x).1.1).const_mul ((q:ℂ)^2)).hasDerivWithinAt

/-- Both fundamental columns at zero energy, with the same choice of ODE
solution as the general theorem. The positive height parameter permits writing
the Dirichlet column as a literal quotient. -/
theorem zero_columns (proofU : FiniteProfile (fun _ : ℝ => (1:ℝ))) {q x : ℝ}
    (hq : 0 < q) (hx : 0 ≤ x) :
    c proofU q x = Real.cosh (q*x) ∧ v proofU q x = q*Real.sinh (q*x) ∧
    ((dirichlet proofU q).y 0 x).re = Real.sinh (q*x)/q ∧
    ((dirichlet proofU q).v 0 x).re = Real.cosh (q*x) := by
  have hf : (cosineState q).y 0 = 1 ∧ (cosineState q).v 0 = 0 := by
    simp [cosineState, Square.well_zero, Square.wellD_zero, Square.h, hq.ne']
  have hg : (sineState q).y 0 = 0 ∧ (sineState q).v 0 = 1 := by
    simp [sineState, Square.well_zero, Square.wellD_zero, Square.h, hq.ne']
  have hn := represent (cosineState q) (sineState q) (state (neumann proofU q) 0) hf hg hx
  have hd := represent (cosineState q) (sineState q) (state (dirichlet proofU q) 0) hf hg hx
  simp only [state, (neumann_initial proofU q 0).1, (neumann_initial proofU q 0).2,
    one_mul, zero_mul, add_zero] at hn
  simp only [state, (dirichlet_initial proofU q 0).1, (dirichlet_initial proofU q 0).2,
    one_mul, zero_mul, zero_add] at hd
  simp only [c, v, hn.1, hn.2, hd.1, hd.2, cosineState, sineState,
    Square.well_zero, Square.wellD_zero, Square.h, ite_eq_right hq.ne', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  repeat' apply And.intro
  all_goals first | trivial | (field_simp [hq.ne'])

/-- Elementary transfer constants, stated for the profile object itself. -/
theorem square_transfer (B : Barrier) (hU : B.U = fun _ => 1) {q : ℝ} (hq : 0<q) :
    B.action q = q*B.d ∧ B.K q = q*Real.sinh (q*B.d) ∧
    B.Fzero q = Real.cosh (q*B.d)+B.a*q*Real.sinh (q*B.d) := by
  obtain ⟨a,d,U,finite,ha,hd,hn,hb,hf⟩ := B
  dsimp only at hU
  subst U
  obtain ⟨_,hv,_,hD⟩ := zero_columns finite hq hd.le
  change q*(∫ x : ℝ in (0:ℝ)..d, Real.sqrt 1) = q*d ∧
    v finite q d = _ ∧ ((dirichlet finite q).v ((0:ℂ)^2) d).re + a*v finite q d = _
  simp [hv, hD, mul_assoc]

/-- The width coefficient belongs to the pole selected in the general model.
There is no unit-well convention in this formula. -/
theorem width_prefactor (B : Barrier) (hU : B.U = fun _ => 1) {P : ℝ → ℂ}
    (hP : B.GroundPole P) :
    Tendsto (fun q => Barrier.Gamma P q * q^2 * Real.exp (2*q*B.d)) atTop
      (𝓝 (16*(ProfileBox.freq B.a)^3/B.a)) := by
  have htop : Tendsto (fun q : ℝ => q*B.d) atTop atTop :=
    tendsto_id.atTop_mul_const B.width_pos
  have he : Tendsto (fun q : ℝ => Real.exp (-(q*B.d))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp htop
  have hc : Tendsto (fun q : ℝ => B.K q/(q*Real.exp (q*B.d))) atTop (𝓝 (1/2:ℝ)) := by
    have hh := ((tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℝ))).sub (he.pow 2)).div_const 2
    norm_num at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    rw [(square_transfer B hU hq).2.1, Real.sinh_eq, Real.exp_neg]
    field_simp [hq.ne', (Real.exp_pos (q*B.d)).ne']
  have hr := hP.width.div (hc.pow 2) (by norm_num)
  convert hr.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [eventually_gt_atTop (0:ℝ), B.K_top.eventually_gt_atTop 0] with q hq hK
    have hexp : Real.exp (2*q*B.d) = Real.exp (q*B.d)^2 := by
      rw [show 2*q*B.d = q*B.d+q*B.d by ring, Real.exp_add, pow_two]
    rw [hexp]
    change (B.K q^2 * Barrier.Gamma P q)/(B.K q/(q*Real.exp (q*B.d)))^2 = _
    field_simp [hq.ne', hK.ne', (Real.exp_pos _).ne']


/-- The lower real Lambert branch is characterized here by its inverse
equation and the inequality w < -1. This formulation avoids any convention
for the other real branch. -/
theorem lambert_lower_characterization {D : ℝ} (hD : Action.balance 3 < D) :
    ∀ w : ℝ, (w < -1 ∧ w*Real.exp w = -(Real.exp (-D/3))/3) ↔
      w = -(Action.lateRoot D)/3 := by
  have hroot := Action.lateRoot_spec hD
  have algebra {x : ℝ} (hx : 0 < x) :
      (-x/3)*Real.exp (-x/3) = -(Real.exp (-D/3))/3 ↔ Action.balance x = D := by
    have hexp : Real.exp (Real.log x + (-x/3)) = x*Real.exp (-x/3) := by
      rw [Real.exp_add, Real.exp_log hx]
    constructor
    · intro he
      have h : Real.exp (Real.log x + (-x/3)) = Real.exp (-D/3) := by rw [hexp]; linarith
      have hh := Real.exp_injective h
      unfold Action.balance
      linarith
    · intro h
      unfold Action.balance at h
      rw [show -D/3 = Real.log x + (-x/3) by linarith, hexp]
      ring
  intro w
  constructor
  · rintro ⟨hw,he⟩
    have hx : 3 < -3*w := by linarith
    have harg : -(-3*w)/3 = w := by ring
    have hxEq := (algebra (x := -3*w) (by linarith)).mp (by simpa only [harg] using he)
    have hi := Action.balance_strictMonoOn.injOn hx.le hroot.1.le (hxEq.trans hroot.2.symm)
    linarith
  · rintro rfl
    exact ⟨by linarith [hroot.1], (algebra (by linarith [hroot.1])).mpr hroot.2⟩

/-- Conversion of lifetime counts and momenta to the two dimensional
asymptotics in (6.1). All quantities used as divisors are eventually positive. -/
theorem physical_time_conversion {X Γ κ κR : ℝ → ℝ} {d hbar : ℝ}
    (hd : 0 < d) (_hh : 0 < hbar)
    (hΓ : ∀ᶠ q in atTop, 0 < Γ q) (hκ : ∀ᶠ q in atTop, 0 < κ q)
    (hX : Tendsto (fun q => X q/(κ q*d/hbar)) atTop (𝓝 10))
    (hR : Tendsto (fun q => κR q/κ q) atTop (𝓝 1)) :
    Tendsto (fun q => (X q/Γ q)/(10*κ q*d/(hbar*Γ q))) atTop (𝓝 1) ∧
    Tendsto (fun q => (X q/Γ q)/(10*κR q*d/(hbar*Γ q))) atTop (𝓝 1) := by
  have h1 := hX.div_const 10
  norm_num at h1
  have htime : Tendsto (fun q => (X q/Γ q)/(10*κ q*d/(hbar*Γ q))) atTop (𝓝 1) := by
    apply h1.congr'
    filter_upwards [hΓ,hκ] with q hg hk
    field_simp [hg.ne',hk.ne',hd.ne']
  refine ⟨htime,?_⟩
  have h2 := htime.div hR one_ne_zero
  rw [div_one] at h2
  apply h2.congr'
  filter_upwards [hΓ,hκ,hR.eventually_ne one_ne_zero] with q hg hk hr
  have hkr : κR q ≠ 0 := by
    exact fun hz => hr (by simp [hz])
  change ((X q/Γ q)/(10*κ q*d/(hbar*Γ q)))/(κR q/κ q) = _
  field_simp [hg.ne',hk.ne',hkr,hd.ne']


/-- The exterior sine-normalized pole amplitude. At a simple outgoing zero,
C=2Y and the energy derivative of D=iF is iF'/(2P). -/
theorem exterior_pole_product (B : Barrier) {P : ℝ → ℂ} (hP : B.GroundPole P) :
    Tendsto (fun q => Complex.I * ProfilePole.value B.transfer B.a q (P q) *
      deriv (B.wall q) (P q) / P q) atTop (𝓝 (-Complex.I*B.a/(ProfileBox.freq B.a:ℂ))) := by
  let p := ProfileBox.freq B.a
  have hp : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ProfileBox.freq_pos B.well_pos).ne'
  have hphase : (p:ℂ)*(B.a:ℂ) = (Real.pi:ℂ) := by exact_mod_cast ProfileBox.freq_mul B.well_pos
  have hn := hP.near
  have h := B.transfer_limit
  have hb := ((hn.const_mul Complex.I).mul (h.smallA _ (mem_univ _) P hn)).sub
    (h.largeC _ (mem_univ _) P hn)
  simp only [mul_zero,zero_sub] at hb
  have hD := hn.mul ((Complex.continuous_cos.tendsto _).comp (hn.mul_const (B.a:ℂ)))
  change Tendsto (fun q => ProfilePole.wellD B.a (P q)) atTop
    (𝓝 ((p:ℂ)*Complex.cos ((p:ℂ)*B.a))) at hD
  rw [hphase,Complex.cos_pi,mul_neg_one] at hD
  obtain ⟨r,_,hr⟩ := hP.simple
  have hK := B.K_top.eventually_gt_atTop 0
  have hY : Tendsto (fun q => (B.K q:ℂ)*ProfilePole.value B.transfer B.a q (P q))
      atTop (𝓝 (p:ℂ)) := by
    have hQ := hD.div hb (neg_ne_zero.mpr one_ne_zero)
    simp only [neg_div_neg_eq,div_one] at hQ
    apply hQ.congr'
    filter_upwards [hr,hK,hn.eventually_ne hp,hb.eventually_ne (neg_ne_zero.mpr one_ne_zero)]
      with q hq hk hnq hz
    have hwall := hq.2.2.2.1
    change ProfilePole.wall B.transfer B.a q (P q) / P q = 0 at hwall
    have halg := ProfilePole.amplitude_identity B.real_transfer ((div_eq_zero_iff.mp hwall).resolve_right hnq)
    apply (div_eq_iff hz).mpr
    dsimp only
    rw [← halg]
    field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
  have hLim := (((hY.const_mul Complex.I).mul hP.deriv_limit).div hn hp)
  convert hLim.congr' ?_ using 1
  · congr 1
    change -Complex.I*(B.a:ℂ)/(p:ℂ) = Complex.I*p*(-(B.a:ℂ)/(p:ℂ))/(p:ℂ)
    field_simp [hp]
  · filter_upwards [hK] with q hq
    change (Complex.I*((B.K q:ℂ)*_)*(deriv (B.wall q) (P q)/(B.K q:ℂ)))/P q =
      (Complex.I*_ * deriv (B.wall q) (P q))/P q
    congr 1
    field_simp [Complex.ofReal_ne_zero.mpr hq.ne']

/-- The two free exterior amplitudes after removing their apparent 1/p
singularity. Relative phases from an alternative exit origin cancel. -/
theorem exterior_threshold_product (B : Barrier) (q : ℝ) :
    (-Complex.I * B.jost q (-0)) * (Complex.I * B.jost q 0) = (B.Fzero q:ℂ)^2 := by
  rw [neg_zero, B.jost_zero]
  linear_combination -(B.Fzero q:ℂ)^2*Complex.I_sq

end ABCFormal.PaperSquare
