import ABCFormal.CapSpectrum

/-! Matching the eigenvalue problem for the initial capped rectangle against
the regular spectral mode of the opened rectangle. This identity cancels
both boundary terms at the well edge and exposes two powers of energy in
the denominator at high energy. -/
noncomputable section
namespace ABCFormal.CapWave
open Set Filter MeasureTheory Complex Twilight ABCFormal.Square
open scoped Topology Interval

private theorem CS_deriv (r : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => energyBarrierSine y r) (energyBarrierCosine x r) x ∧
    HasDerivAt (fun y : ℝ => energyBarrierCosine y r) (r*energyBarrierSine x r) x := by
  let k := energySqrt r
  have hk2 : k^2=r := energySqrt_sq r
  simp_rw [energyBarrierSine_eq _ hk2,energyBarrierCosine_eq _ hk2]
  by_cases hk : k=0
  · have hr : r=0 := by rw [←hk2,hk]; simp
    simp only [hk,zero_mul,Complex.cosh_zero,sinhOverK_zero,hr]
    exact ⟨(hasDerivAt_id (x:ℂ)).comp_ofReal,hasDerivAt_const _ _⟩
  simp only [sinhOverK,ite_eq_right hk]
  have d := (hasDerivAt_id (x:ℂ)).const_mul k
  refine ⟨(d.csinh.div_const k).comp_ofReal.congr_deriv ?_,d.ccosh.comp_ofReal.congr_deriv ?_⟩
  · dsimp; field_simp
  · dsimp; rw [← hk2]; field_simp

theorem rectangular_regular_ode (s b : ℝ) (z : ℂ) (x : ℝ) :
    (HasDerivAt (fun y => well s y z) (wellD s x z) x ∧
      HasDerivAt (fun y => wellD s y z) (((s:ℂ)^2-z)*well s x z) x) ∧
    (HasDerivAt (fun y => U s b y z) (V s b x z) x ∧
      HasDerivAt (fun y => V s b y z) (((b:ℂ)^2-z)*U s b x z) x) := by
  obtain ⟨hS,hC⟩ := CS_deriv ((b:ℂ)^2-z) x
  refine ⟨CS_deriv _ x,?_,?_⟩
  · exact ((hC.mul_const _).add (hS.mul_const _)).congr_deriv (by rfl)
  · apply (((hS.const_mul _).mul_const _).add (hC.mul_const _)).congr_deriv
    unfold U well wellD
    ring

private theorem segment {u v f df : ℝ→ℂ} {A B : ℂ} (l : ℝ)
    (hu : ∀ x, HasDerivAt u (v x) x ∧ HasDerivAt v (A*u x) x)
    (hf : ∀ x, HasDerivAt f (df x) x ∧ HasDerivAt df (B*f x) x) :
    (A-B)*(∫ x : ℝ in (0)..l, u x*f x) =
      (v l*f l-u l*df l)-(v 0*f 0-u 0*df 0) := by
  have hd (x : ℝ) : HasDerivAt (fun y => v y*f y-u y*df y) ((A-B)*(u x*f x)) x :=
    (((hu x).2.mul (hf x).1).sub ((hu x).1.mul (hf x).2)).congr_deriv (by ring)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
  exact (continuous_const.mul ((continuous_iff_continuousAt.mpr (fun x => (hu x).1.continuousAt)).mul
    (continuous_iff_continuousAt.mpr (fun x => (hf x).1.continuousAt)))).intervalIntegrable ..

theorem capSpectrum_identity {s b L a K : ℝ} (_hK : 0<K) (hdisp : b^2-K^2=a^2+s^2)
    (hmatch : a*Real.cos a = -K*Real.sin a) (z : ℂ) (hz : (K:ℂ)^2+z≠0) :
    (((a^2+s^2:ℝ):ℂ)-z)*((K:ℂ)^2+z)*capSpectrum s b L a K z =
      (b:ℂ)^2*((Real.sin a*Real.exp (-(K*L)):ℝ):ℂ)*((K:ℂ)*U s b L z + V s b L z) := by
  let E := ((a^2+s^2:ℝ):ℂ)
  let ki := fun y : ℝ => ((Real.sin (a*y)):ℂ)
  let dki := fun y : ℝ => ((a*Real.cos (a*y):ℝ):ℂ)
  let g := fun y : ℝ => ((Real.sin a*Real.exp (-(K*y)):ℝ):ℂ)
  have h1 (x : ℝ) : HasDerivAt ki (dki x) x ∧ HasDerivAt dki ((((s:ℂ)^2)-E)*ki x) x := by
    have d := (hasDerivAt_id x).const_mul a
    refine ⟨d.sin.ofReal_comp.congr_deriv ?_,(d.cos.const_mul a).ofReal_comp.congr_deriv ?_⟩
    · dsimp [dki]; push_cast; ring
    · dsimp [ki,E]; push_cast; ring
  have h2 (x : ℝ) : HasDerivAt g (-(K:ℂ)*g x) x ∧
      HasDerivAt (fun y => -(K:ℂ)*g y) (((b:ℂ)^2-E)*g x) x := by
    have hg : HasDerivAt g (-(K:ℂ)*g x) x := by
      apply ((((hasDerivAt_id x).const_mul K).neg.exp).const_mul (Real.sin a)).ofReal_comp.congr_deriv
      dsimp [g]; push_cast; ring
    refine ⟨hg,(hg.const_mul _).congr_deriv ?_⟩
    have hh : (b:ℂ)^2-(K:ℂ)^2=E := by dsimp [E]; exact_mod_cast hdisp
    linear_combination -(g x)*hh
  have hW := segment 1 (fun y => (rectangular_regular_ode s b z y).1) h1
  have hB := segment L (fun y => (rectangular_regular_ode s b z y).2) h2
  have zeroS (r : ℝ) : well r 0 z=0 := by
    rw [well,energyBarrierSine_eq _ (energySqrt_sq _)]; simp [sinhOverK]
  have zeroC (r : ℝ) : wellD r 0 z=1 := by
    rw [wellD,energyBarrierCosine_eq _ (energySqrt_sq _)]; simp
  have U0 : U s b 0 z=well s 1 z := by simp [U,zeroS,zeroC]
  have V0 : V s b 0 z=wellD s 1 z := by simp [V,zeroS,zeroC]
  have hk0 : ki 0=0 := by simp [ki]
  have hk1 : ki 1=(Real.sin a:ℂ) := by simp [ki]
  have hd1 : dki 1= -(K:ℂ)*(Real.sin a:ℂ) := by
    change ((a*Real.cos (a*1):ℝ):ℂ)=_
    rw [mul_one,hmatch,Complex.ofReal_mul,Complex.ofReal_neg]
  have hg0 : g 0=(Real.sin a:ℂ) := by simp [g]
  simp only [U0,V0,hk0,hk1,hg0,zeroS,zeroC,hd1,zero_mul,mul_zero,sub_zero] at hW hB
  have hid : (E-z)*capFinite s b L a K z = g L*((K:ℂ)*U s b L z+V s b L z) := by
    unfold capFinite
    change (E-z)*((∫ y : ℝ in (0)..1, well s y z*ki y)+(∫ y : ℝ in (0)..L,U s b y z*g y))=_
    linear_combination hW+hB
  have he : (b:ℂ)^2-(K:ℂ)^2=E := by dsimp [E]; exact_mod_cast hdisp
  change (E-z)*((K:ℂ)^2+z)*(capFinite s b L a K z+g L*((K:ℂ)*U s b L z+V s b L z)/((K:ℂ)^2+z))=_
  rw [mul_add, show (E-z)*((K:ℂ)^2+z)*(g L*((K:ℂ)*U s b L z+V s b L z)/((K:ℂ)^2+z))=
    (E-z)*(g L*((K:ℂ)*U s b L z+V s b L z)) by field_simp]
  change _=(b:ℂ)^2*g L*((K:ℂ)*U s b L z+V s b L z)
  linear_combination ((K:ℂ)^2+z)*hid-g L*((K:ℂ)*U s b L z+V s b L z)*he

theorem cap_parameters_equations (s : ℝ) :
    ∀ᶠ b : ℝ in atTop, 0<capK s b ∧ b^2-(capK s b)^2=(capA s b)^2+s^2 ∧
      capA s b*Real.cos (capA s b) = -(capK s b)*Real.sin (capA s b) := by
  have hq := ABCFormal.OffsetBranch.physical_height_tendsto s
  filter_upwards [hq.eventually_gt_atTop Real.pi,(cap_parameters_limit s).2.eventually_gt_atTop 0,
    eventually_gt_atTop (|s|+1)] with b hb hK hbig
  let q := capHeight s b
  have hqπ : Real.pi<q := hb
  have hq0 := Real.pi_pos.trans hqπ
  obtain ⟨ha,hr⟩ := asymptoticReferenceRoot_spec hq0
  have ha' : capA s b<q := ha.2.trans hqπ
  have hplus : 0 ≤ b+|s| := by linarith [abs_nonneg s]
  have hminus : 0 ≤ b-|s| := by linarith
  have hq2 : q^2=b^2-s^2 := Real.sq_sqrt (by nlinarith [sq_abs s,mul_nonneg hminus hplus])
  have hk : (capK s b)^2=q^2-(capA s b)^2 :=
    barrierMomentum_sq ((sq_le_sq₀ ha.1.le hq0.le).2 ha'.le)
  have he := referenceRoot_matching hq0 ha.1 ha'.le hr
  change Real.cos (capA s b)+capK s b/capA s b*Real.sin (capA s b)=0 at he
  have hn : capA s b≠0 := ha.1.ne'
  field_simp [hn] at he
  exact ⟨hK,by linarith,by linarith only [he]⟩

end ABCFormal.CapWave
