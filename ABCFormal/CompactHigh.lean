import ABCFormal.RealShooting
import ABCFormal.StripDecay

/-! Uniform high-momentum estimates for a continuous potential on a finite
interval. The two running-wave amplitudes have derivative V times the regular
solution. On a fixed strip their integrated inequalities absorb the potential
term at large momentum. -/
noncomputable section
namespace ABCFormal.Compact.Transfer
open Set Complex Filter MeasureTheory
open scoped Topology Interval
variable {V : ℝ→ℝ} (T : Compact.Transfer V)
private def phase (p : ℂ) (x : ℝ) := Complex.exp (I*p*x)
private def amp (p : ℂ) (x : ℝ) := phase p x*T.F x p

private theorem ph_deriv (p : ℂ) (x : ℝ) :
    HasDerivAt (phase p) ((I*p)*phase p x) x := by
  change HasDerivAt (fun y : ℝ => Complex.exp (I*p*y)) _ x
  simpa [phase, mul_comm _ (Complex.exp _)] using
    (((hasDerivAt_id (x:ℂ)).const_mul (I*p)).cexp).comp_ofReal
private theorem ph_bound {p : ℂ} (hp : |p.im|≤1) {R x : ℝ} (hx : x∈Icc 0 R) :
    ‖phase p x‖≤Real.exp R := by
  rw [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply Real.exp_le_exp.mpr
  have h := (abs_le.mp hp).1
  nlinarith [hx.2,mul_nonneg (show 0≤1+p.im by linarith) hx.1]

private theorem amp_deriv (p : ℂ) (x : ℝ) :
    HasDerivAt (T.amp p) (phase p x*((V x:ℂ)*T.s (p^2) x)) x := by
  obtain ⟨hs,hd,_,_⟩ := T.ode (p^2) x
  exact ((ph_deriv p x).mul (hd.sub (hs.const_mul (I*p)))).congr_deriv (by
    simp only [Pi.sub_apply]
    linear_combination (norm:=ring) -(p^2*phase p x*T.s (p^2) x)*Complex.I_sq)
private theorem amp_zero (p : ℂ) : T.amp p 0=1 := by
  simp [amp,F,phase,(T.initial (p^2)).1,(T.initial (p^2)).2.1]
private theorem F_eq_amp (p : ℂ) (x : ℝ) : T.F x p=phase (-p) x*T.amp p x := by
  unfold amp
  rw [← mul_assoc]
  unfold phase
  rw [←Complex.exp_add,show I*(-p)*(x:ℂ)+I*p*x=0 by ring,Complex.exp_zero,one_mul]

/-- The regular wave is O(1/|p|), its spatial derivative is O(1), and both
outgoing determinants stay bounded away from zero. All constants depend
only on the fixed interval and potential. -/
theorem high_transfer (hV : Continuous V) {R : ℝ} (hR : 0≤R) :
    ∃ P K : ℝ, 1≤P ∧ 0<K ∧ ∀ p : ℂ, |p.im|≤1 → P≤‖p‖ →
      (∀ x∈Icc 0 R, ‖p‖*‖T.s (p^2) x‖≤K ∧ ‖T.ds (p^2) x‖≤K) ∧
      1/K ≤ ‖T.F R p‖ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV.continuousOn (s:=Icc 0 R))
  let A := Real.exp R
  let C := (A*max M 0)*R
  have hA : 0<A := Real.exp_pos _
  have hA1 : 1≤A := Real.one_le_exp_iff.mpr hR
  have hC : 0≤C := mul_nonneg (mul_nonneg hA.le (le_max_right ..)) hR
  refine ⟨4*A*C+1,4*A,by linarith [mul_nonneg hA.le hC],by positivity,?_⟩
  intro p hp hP
  let u := T.s (p^2)
  have cu := continuous_iff_continuousAt.mpr fun x => (T.ode (p^2) x).1.continuousAt
  obtain ⟨y,hy,hymax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hR⟩ cu.norm.continuousOn
  let D := ‖u y‖
  have hD : 0≤D := norm_nonneg _
  have hmax (x : ℝ) (hx : x∈Icc 0 R) : ‖u x‖≤D := hymax hx
  have difference {r : ℂ} (hr : |r.im|≤1) (hrp : r^2=p^2) (x : ℝ) (hx : x∈Icc 0 R) :
      ‖T.amp r x-1‖ ≤ C*D := by
    have hb (t : ℝ) (ht : t∈Icc 0 R) :
        ‖phase r t*((V t:ℂ)*T.s (r^2) t)‖ ≤ A*(max M 0*D) := by
      rw [hrp]; simp only [norm_mul,Complex.norm_real]
      exact mul_le_mul (ph_bound hr ht)
        (mul_le_mul ((hM t ht).trans (le_max_left ..)) (hmax t ht) (norm_nonneg _) (le_max_right ..))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA.le
    have eq := (convex_Icc (0:ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (T.amp_deriv r t).hasDerivWithinAt) hb (left_mem_Icc.mpr hR) hx
    rw [T.amp_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] at eq
    apply eq.trans
    dsimp only [C]
    calc A*(max M 0*D)*x ≤ A*(max M 0*D)*R :=
          mul_le_mul_of_nonneg_left hx.2 (by positivity)
       _ = _ := by ring
  have hg (r : ℂ) (hr : |r.im|≤1) (hrp : r^2=p^2) (x : ℝ) (hx : x∈Icc 0 R) :
      ‖T.F x r‖≤A*(1+C*D) := by
    rw [T.F_eq_amp,norm_mul]
    have hh := norm_sub_norm_le (T.amp r x) 1
    simp only [norm_one] at hh
    have ha : ‖T.amp r x‖≤1+C*D := by linarith [difference hr hrp x hx]
    exact mul_le_mul (ph_bound (by simpa using hr) hx) ha (norm_nonneg _) hA.le
  have hn : |(-p).im|≤1 := by simpa using hp
  have h2 (x : ℝ) (hx : x∈Icc 0 R) : ‖p‖*‖u x‖≤A*(1+C*D) := by
    have eq : 2*I*p*u x=T.F x (-p)-T.F x p := by dsimp [F,u]; rw [neg_sq]; ring
    have h1 := (norm_sub_le (T.F x (-p)) (T.F x p)).trans (add_le_add
      (hg (-p) hn (neg_sq _) x hx) (hg p hp rfl x hx))
    rw [←eq] at h1
    simp only [norm_mul,Complex.norm_two,Complex.norm_I,mul_one] at h1
    nlinarith only [h1]
  have hcore : C*D≤1/2 := by
    have h1 := h2 y hy
    change ‖p‖*D≤A*(1+C*D) at h1
    have h2' := mul_le_mul_of_nonneg_right hP hD
    apply le_of_mul_le_mul_left (a:=A) _ hA
    nlinarith only [h1,h2',hD,mul_nonneg (mul_nonneg hA.le hC) hD]
  have htop (x : ℝ) (hx : x∈Icc 0 R) : ‖p‖*‖u x‖≤2*A := (h2 x hx).trans
    (by nlinarith [mul_le_mul_of_nonneg_left hcore hA.le])
  constructor
  · intro x hx
    have hd : T.ds (p^2) x=T.F x p + I*p*u x := by dsimp [F,u]; ring
    refine ⟨(htop x hx).trans (by linarith),?_⟩
    rw [hd]
    apply (norm_add_le ..).trans
    simp only [norm_mul, Complex.norm_I,one_mul]
    have fBound := hg p hp rfl x hx
    nlinarith only [fBound,htop x hx,mul_le_mul_of_nonneg_left hcore hA.le,hA.le]
  · have hgt := difference hp rfl R (right_mem_Icc.mpr hR)
    have hqn := norm_sub_norm_le (1:ℂ) (T.amp p R)
    rw [norm_one,norm_sub_rev] at hqn
    have half : 1/2≤‖T.amp p R‖ := by linarith
    rw [amp,norm_mul] at half
    have hh := mul_le_mul_of_nonneg_right (ph_bound hp (right_mem_Icc.mpr hR)) (norm_nonneg (T.F R p))
    rw [div_le_iff₀ (by positivity : 0<4*A)]
    nlinarith only [half,hh]

end ABCFormal.Compact.Transfer
