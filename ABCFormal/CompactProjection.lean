import ABCFormal.CompactHigh
import Twilight.StripBounds
/-! One spatial integration by parts trades p² against the ODE, so a C¹
preparation on the detector interval has O(p⁻²) regular-wave projection. -/
noncomputable section
namespace ABCFormal.Compact
open Set Complex MeasureTheory Filter
open scoped Topology Interval
theorem high_overlap {V : ℝ→ℝ} (hV : Continuous V) {L R : ℝ} (hL : 0≤L) (hLR : L≤R)
    {ψ dψ : ℝ→ℝ} (hc : Continuous ψ) (hd : Continuous dψ)
    (hψ : ∀ x∈Icc 0 L, HasDerivAt ψ (dψ x) x) {K : ℝ} (hK : 0<K) :
    ∃ M : ℝ, 0≤M ∧ ∀ p : ℂ, 1≤‖p‖ →
      (∀ x∈Icc 0 R, ‖p‖*‖(canonicalTransfer hV).s (p^2) x‖≤K ∧ ‖(canonicalTransfer hV).ds (p^2) x‖≤K) →
      ‖p‖^2*‖compactOverlap hV L ψ (p^2)‖≤M := by
  have bound (f : ℝ→ℝ) (hf : Continuous f) := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s:=Icc 0 L))
  obtain ⟨M,hM⟩ := bound (fun x => V x*ψ x) (hV.mul hc)
  obtain ⟨D,hD⟩ := bound dψ hd
  let C := K*(max M 0+max D 0)
  refine ⟨C*L+K*(‖ψ L‖+‖ψ 0‖),by dsimp [C]; positivity,?_⟩
  intro p hp hv
  let T := canonicalTransfer hV
  let s := T.s (p^2)
  let ds := T.ds (p^2)
  have sub : Icc 0 L ⊆ Icc 0 R := fun _ hx => ⟨hx.1,hx.2.trans hLR⟩
  have sB (x : ℝ) (hx : x∈Icc 0 L) : ‖s x‖≤K := (by nlinarith only [mul_le_mul_of_nonneg_right hp (norm_nonneg (s x))] : ‖s x‖ ≤ ‖p‖*‖s x‖).trans (hv x (sub hx)).1
  have dB (x : ℝ) (hx : x∈Icc 0 L) : ‖ds x‖≤K := (hv x (sub hx)).2
  let f := fun x : ℝ => s x*(ψ x:ℂ)
  let g := fun x : ℝ => s x*((V x*ψ x:ℝ):ℂ)+ds x*(dψ x:ℂ)
  let w := fun x : ℝ => ds x*(ψ x:ℂ)
  have sc : Continuous s := continuous_iff_continuousAt.mpr fun x => (T.ode (p^2) x).1.continuousAt
  have dc : Continuous ds := continuous_iff_continuousAt.mpr fun x => (T.ode (p^2) x).2.1.continuousAt
  have Cf : Continuous f := sc.mul (Complex.continuous_ofReal.comp hc)
  have Cg : Continuous g := (sc.mul (Complex.continuous_ofReal.comp (hV.mul hc))).add (dc.mul (Complex.continuous_ofReal.comp hd))
  have dw (x : ℝ) (hx : x∈Icc 0 L) : HasDerivAt w (g x-p^2*f x) x := by
    apply ((T.ode (p^2) x).2.1.mul (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hψ x hx))).congr_deriv
    dsimp [g,f,s,ds]; push_cast; ring
  have ig : IntervalIntegrable g volume 0 L := Cg.intervalIntegrable _ _
  have ifp : IntervalIntegrable (fun x => p^2*f x) volume 0 L := (continuous_const.mul Cf).intervalIntegrable _ _
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=L) (fun x hx => dw x (uIcc_of_le hL ▸ hx)) (ig.sub ifp)
  rw [intervalIntegral.integral_sub ig ifp,intervalIntegral.integral_const_mul] at H
  have eq : p^2*compactOverlap hV L ψ (p^2) = (∫ x in (0:ℝ)..L, g x)-(w L-w 0) := by
    change p^2*(∫ x in (0:ℝ)..L, f x)=_
    linear_combination -H
  have Gb : ‖∫ x in (0:ℝ)..L,g x‖≤C*L := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C) ?_).trans_eq
    · simp [abs_of_nonneg hL]
    intro x hx
    have hx' : x∈Icc 0 L := ⟨(uIoc_of_le hL ▸ hx).1.le,(uIoc_of_le hL ▸ hx).2⟩
    apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_real]
    rw [←norm_mul (V x) (ψ x)]
    rw [show C=K*max M 0+K*max D 0 by dsimp [C]; ring]
    exact add_le_add (mul_le_mul (sB x hx') ((hM x hx').trans (le_max_left ..)) (norm_nonneg _) hK.le)
      (mul_le_mul (dB x hx') ((hD x hx').trans (le_max_left ..)) (norm_nonneg _) hK.le)
  rw [←norm_pow,←norm_mul,eq]
  apply (norm_sub_le ..).trans (add_le_add Gb ((norm_sub_le ..).trans ?_))
  simp only [w,norm_mul,Complex.norm_real,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (dB L (right_mem_Icc.mpr hL)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (dB 0 (left_mem_Icc.mpr hL)) (norm_nonneg _))

/-- Nonvanishing of the exact determinant at every real continuum energy. -/
theorem Transfer.real_delta_ne {V : ℝ→ℝ} (T : Transfer V) (hV : ∀ x, 0≤x → 0≤V x)
    {R E : ℝ} (hR : 0≤R) (hE : 0≤E) : T.delta R E≠0 := by
  rcases hE.eq_or_lt with e|hp
  · rw [←e,Complex.ofReal_zero]; exact T.delta_zero_ne hV hR
  intro H
  obtain ⟨sI,dI⟩ := T.shoot_real E R
  have hr := congrArg Complex.re H
  simp [Transfer.delta,pow_two,Complex.mul_re,sI,dI] at hr
  obtain ⟨ds0,s0⟩ : (T.ds E R).re=0 ∧ (T.s E R).re=0 := by
    obtain ⟨h1,h2⟩ := add_eq_zero_iff_of_nonneg (mul_self_nonneg (T.ds E R).re)
      (mul_nonneg hp.le (mul_self_nonneg (T.s E R).re)) |>.mp hr
    exact ⟨mul_self_eq_zero.mp h1,mul_self_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hp.ne')⟩
  exact T.shoot_nondegenerate E R s0 ds0

/-- The principal-root momentum of the horizontal energy strip is large
and remains in the uniform momentum strip. -/
theorem high_energy_root {P : ℝ} (hP : 1≤P) {z : ℂ} (hr : P^2≤z.re) (hi : |z.im|≤1) :
    let p := rootEnergy z
    p^2=z ∧ Real.sqrt z.re ≤ ‖p‖ ∧ P≤‖p‖ ∧ |p.im|≤1 := by
  let p := rootEnergy z
  have hs : p^2=z := Twilight.energySqrt_sq z
  have hr0 := (sq_nonneg P).trans hr
  have hw : Real.sqrt z.re≤‖p‖ := (Real.sqrt_le_iff).mpr ⟨norm_nonneg _,by
    rw [←norm_pow,hs];exact Complex.re_le_norm _⟩
  have hP' : P≤Real.sqrt z.re := (Real.le_sqrt (zero_le_one.trans hP) hr0).mpr hr
  have he : (I*p)^2= -z := by rw [mul_pow,Complex.I_sq,hs,neg_one_mul]
  have hi' := Twilight.squareRoot_re_bound he (show (-z).re≤0 by simpa) (show |(-z).im|≤1 by simpa)
  refine ⟨hs,hw,hP'.trans hw,?_⟩
  simpa [Complex.mul_re] using hi'
end ABCFormal.Compact
