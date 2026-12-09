import ABCFormal.ProfileActionEndpoint
import ABCFormal.StripDecay

/-! High-energy transfer of the actual wall solution across a finite barrier
with bounded potential and right-hand spatial equations at its interfaces. -/
noncomputable section
namespace ABCFormal.ProfileEndpoint
open Set Complex Filter MeasureTheory ProfileTransfer ProfileBox
open scoped Topology Interval
variable {V : ℝ→ℝ} (f g : Column V)

private def phase (a : ℝ) (p : ℂ) (x : ℝ) := Complex.exp (I*p*((a:ℂ)+x))
private def amp (a : ℝ) (p : ℂ) (x : ℝ) := phase a p x*jost f g a x p

private theorem ph_deriv (a : ℝ) (p : ℂ) (x : ℝ) :
    HasDerivAt (phase a p) ((I*p)*phase a p x) x := by
  have h := ((((hasDerivAt_id (x:ℂ)).const_add (a:ℂ)).const_mul (I*p)).cexp).comp_ofReal
  change HasDerivAt (fun y : ℝ => Complex.exp (I * p * ((a:ℂ) + y))) _ x
  simpa [phase, mul_comm] using! h
private theorem ph_bound {p : ℂ} (hp : |p.im|≤1) {R a x : ℝ} (ha : 0≤a) (hx : x∈Icc 0 R) :
    ‖phase a p x‖≤Real.exp (a+R) := by
  rw [phase,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.add_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,one_mul,
    zero_add,sub_zero,add_zero,zero_sub]
  apply Real.exp_le_exp.mpr
  have h := (abs_le.mp hp).1
  nlinarith [mul_nonneg (show 0≤1+p.im by linarith) (add_nonneg ha hx.1),hx.2]

private theorem amp_deriv (a : ℝ) (p : ℂ) (x : ℝ) :
    HasDerivWithinAt (amp f g a p) (phase a p x*((V x:ℂ)*exitY f g a x (p^2))) (Ici x) x := by
  let u := Square.well 0 a (p^2)
  let v := Square.wellD 0 a (p^2)
  have hs := (((f.dy (p^2) x).mul_const u).fun_add ((g.dy (p^2) x).mul_const v))
  have hd := (((f.dv (p^2) x).mul_const u).fun_add ((g.dv (p^2) x).mul_const v))
  apply (((ph_deriv a p x).hasDerivWithinAt).fun_mul (hd.fun_sub (hs.const_mul (I*p)))).congr_deriv
  unfold exitY
  dsimp only [u,v]
  linear_combination (norm:=ring) -(p^2*phase a p x*(f.y (p^2) x*Square.well 0 a (p^2)+g.y (p^2) x*Square.wellD 0 a (p^2)))*Complex.I_sq

private theorem amp_zero (a : ℝ) (p : ℂ)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1) :
    amp f g a p 0=1 := by
  simp only [amp,phase,jost,exitD,exitY,(hf _).1,(hf _).2,(hg _).1,(hg _).2,Complex.ofReal_zero,
    zero_mul,zero_add,add_zero,one_mul,mode_energy,cosine_energy]
  have hs : p*mode p a=sin (p*a) := by
    by_cases hp : p=0
    · simp [hp]
    · rw [mode_eq hp]; field_simp
  have hE := Complex.exp_mul_I (-(p*a))
  simp only [Complex.cos_neg,Complex.sin_neg,neg_mul] at hE
  rw [show cos (p*a)-I*p*mode p a=exp (-(p*a)*I) by rw [neg_mul,hE,← hs];ring, ← Complex.exp_add]
  rw [show I*p*(a:ℂ)+(-(p*a)*I)=0 by ring, Complex.exp_zero]

private theorem jost_eq_amp (a : ℝ) (p : ℂ) (x : ℝ) : jost f g a x p=phase a (-p) x*amp f g a p x := by
  unfold amp
  rw [← mul_assoc]
  unfold phase
  rw [←Complex.exp_add,show I*(-p)*((a:ℂ)+x)+I*p*((a:ℂ)+x)=0 by ring,Complex.exp_zero,one_mul]
/-- The regular wave is O(1/|p|), its spatial derivative is O(1), and both
outgoing determinants stay bounded away from zero. All constants depend
only on the fixed interval and potential. -/
theorem high_transfer {a R : ℝ} (ha : 0≤a) (hR : 0≤R)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (hV : ∃ M : ℝ, ∀ x∈Icc 0 R, ‖V x‖≤M) :
    ∃ P K : ℝ, 1≤P ∧ 0<K ∧ ∀ p : ℂ, |p.im|≤1 → P≤‖p‖ →
      (∀ x∈Icc 0 R, ‖p‖*‖exitY f g a x (p^2)‖≤K ∧ ‖exitD f g a x (p^2)‖≤K) ∧
      1/K ≤ ‖jost f g a R p‖ := by
  obtain ⟨M,hM⟩ := hV
  let A := Real.exp (a+R)
  let C := (A*max M 0)*R
  have hA : 0<A := Real.exp_pos _
  have hA1 : 1≤A := Real.one_le_exp_iff.mpr (add_nonneg ha hR)
  have hC : 0≤C := mul_nonneg (mul_nonneg hA.le (le_max_right ..)) hR
  refine ⟨4*A*C+1,4*A,by linarith [mul_nonneg hA.le hC],by positivity,?_⟩
  intro p hp hP
  let u := fun t => exitY f g a t (p^2)
  have cu : Continuous u := ((f.cy (p^2)).mul continuous_const).add ((g.cy (p^2)).mul continuous_const)
  obtain ⟨y,hy,hymax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hR⟩ cu.norm.continuousOn
  let D := ‖u y‖
  have hD : 0≤D := norm_nonneg _
  have hmax (x : ℝ) (hx : x∈Icc 0 R) : ‖u x‖≤D := hymax hx
  have difference {r : ℂ} (hr : |r.im|≤1) (hrp : r^2=p^2) (x : ℝ) (hx : x∈Icc 0 R) :
      ‖amp f g a r x-1‖ ≤ C*D := by
    have hb (t : ℝ) (ht : t∈Icc 0 R) :
        ‖phase a r t*((V t:ℂ)*exitY f g a t (r^2))‖ ≤ A*(max M 0*D) := by
      rw [hrp]; simp only [norm_mul,Complex.norm_real]
      exact mul_le_mul (ph_bound hr ha ht)
        (mul_le_mul ((hM t ht).trans (le_max_left ..)) (hmax t ht) (norm_nonneg _) (le_max_right ..))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA.le
    have ca : Continuous (amp f g a r) := by
      unfold amp phase jost exitD exitY
      apply Continuous.mul
      · fun_prop
      · exact (((f.cv _).mul continuous_const).add ((g.cv _).mul continuous_const)).sub
          (continuous_const.mul (((f.cy _).mul continuous_const).add ((g.cy _).mul continuous_const)))
    have eq := norm_image_sub_le_of_norm_deriv_right_le_segment ca.continuousOn
      (fun t _ => amp_deriv f g a r t) (fun t ht => hb t ⟨ht.1,ht.2.le⟩) x hx
    rw [amp_zero f g a r hf hg,sub_zero] at eq
    apply eq.trans
    dsimp only [C]
    calc A*(max M 0*D)*x ≤ A*(max M 0*D)*R :=
          mul_le_mul_of_nonneg_left hx.2 (by positivity)
       _ = _ := by ring
  have hg (r : ℂ) (hr : |r.im|≤1) (hrp : r^2=p^2) (x : ℝ) (hx : x∈Icc 0 R) :
      ‖jost f g a x r‖≤A*(1+C*D) := by
    rw [jost_eq_amp,norm_mul]
    have hh := norm_sub_norm_le (amp f g a r x) 1
    simp only [norm_one] at hh
    have hamp : ‖amp f g a r x‖≤1+C*D := by linarith [difference hr hrp x hx]
    exact mul_le_mul (ph_bound (by simpa using hr) ha hx) hamp (norm_nonneg _) hA.le
  have hn : |(-p).im|≤1 := by simpa using hp
  have h2 (x : ℝ) (hx : x∈Icc 0 R) : ‖p‖*‖u x‖≤A*(1+C*D) := by
    have eq : 2*I*p*u x=jost f g a x (-p)-jost f g a x p := by dsimp [jost,u]; rw [neg_sq]; ring
    have h1 := (norm_sub_le (jost f g a x (-p)) (jost f g a x p)).trans (add_le_add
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
    have hd : exitD f g a x (p^2)=jost f g a x p + I*p*u x := by dsimp [jost,u]; ring
    refine ⟨(htop x hx).trans (by linarith),?_⟩
    rw [hd]
    apply (norm_add_le ..).trans
    simp only [norm_mul, Complex.norm_I,one_mul]
    have fBound := hg p hp rfl x hx
    nlinarith only [fBound,htop x hx,mul_le_mul_of_nonneg_left hcore hA.le,hA.le]
  · have hgt := difference hp rfl R (right_mem_Icc.mpr hR)
    have hqn := norm_sub_norm_le (1:ℂ) (amp f g a p R)
    rw [norm_one,norm_sub_rev] at hqn
    have half : 1/2≤‖amp f g a p R‖ := by linarith
    rw [amp,norm_mul] at half
    have hh := mul_le_mul_of_nonneg_right (ph_bound hp ha (right_mem_Icc.mpr hR)) (norm_nonneg (jost f g a R p))
    rw [div_le_iff₀ (by positivity : 0<4*A)]
    nlinarith only [half,hh]

end ABCFormal.ProfileEndpoint
