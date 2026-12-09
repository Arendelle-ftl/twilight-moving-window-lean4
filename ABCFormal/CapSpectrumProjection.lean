import ABCFormal.CapSpectrum

/-! The rational exterior term in the full capped spectrum is the literal
spatial integral of the propagated regular mode against the exponential tail.
The statement includes the real continuum and a complex neighborhood of it. -/
noncomputable section
namespace ABCFormal.CapWave
open Set Filter MeasureTheory Twilight Complex ABCFormal.Square
open scoped Topology Interval

def freeExitWave (u v p : ℂ) (y : ℝ) : ℂ :=
  ((u+v/(I*p))/2)*Complex.exp (I*p*y)+((u-v/(I*p))/2)*Complex.exp (I*(-p)*y)

theorem freeExitWave_eq (u v p : ℂ) (y : ℝ) (hp : p≠0) :
    freeExitWave u v p y = u*energyBarrierCosine y (-(p^2))+v*energyBarrierSine y (-(p^2)) := by
  have hsq : (I*p)^2= -(p^2) := by rw [mul_pow,Complex.I_sq]; ring
  rw [energyBarrierCosine_eq _ hsq,energyBarrierSine_eq _ hsq]
  simp only [freeExitWave,sinhOverK,ite_eq_right (mul_ne_zero I_ne_zero hp),
    Complex.cosh,Complex.sinh, mul_neg, neg_mul]
  field_simp [I_ne_zero,hp]; ring

private theorem exterior_integrable (N p : ℂ) (L a K : ℝ) (hdom : 0<K+p.im) :
    IntegrableOn (fun y : ℝ => (N*Complex.exp (I*p*y))*
      ((Real.sin a*Real.exp (-(K*L))*Real.exp (-(K*y)):ℝ):ℂ)) (Ioi 0) := by
  let Z := I*p-(K:ℂ)
  have hZ : Z.re<0 := by
    simp only [Z, Complex.sub_re, Complex.I_mul_re, Complex.ofReal_re]
    linarith
  have H := (integrableOn_exp_mul_complex_Ioi hZ 0).const_mul (N*((Real.sin a*Real.exp (-(K*L)):ℝ):ℂ))
  apply H.congr (Eventually.of_forall (fun y => ?_))
  change N*_ * Complex.exp (Z*y) = _
  rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul]
  dsimp [Z]; rw [sub_mul,sub_eq_add_neg,Complex.exp_add]; push_cast; ring

theorem capSpectrum_spatial {p : ℂ} (hp : p≠0) (s b L a K : ℝ) (hd : |p.im|<K) :
    capSpectrum s b L a K (p^2) =
    (∫ y : ℝ in (0)..1, well s y (p^2)*(Real.sin (a*y):ℂ))+
    (∫ y : ℝ in (0)..L, U s b y (p^2)*((Real.sin a*Real.exp (-(K*y)):ℝ):ℂ))+
    (∫ y : ℝ in Ioi 0, (U s b L (p^2)*energyBarrierCosine y (-(p^2))+
      V s b L (p^2)*energyBarrierSine y (-(p^2)))*
      ((Real.sin a*Real.exp (-(K*L))*Real.exp (-(K*y)):ℝ):ℂ)) := by
  let u := U s b L (p^2)
  let v := V s b L (p^2)
  let N := (u+v/(I*p))/2
  let M := (u-v/(I*p))/2
  let A := ((Real.sin a*Real.exp (-(K*L)):ℝ):ℂ)
  let f := fun y : ℝ => ((Real.sin a*Real.exp (-(K*L))*Real.exp (-(K*y)):ℝ):ℂ)
  have H1 : 0<K+p.im := by linarith [(abs_lt.mp hd).1]
  have H2 : 0<K+(-p).im := by simp only [Complex.neg_im]; linarith [(abs_lt.mp hd).2]
  have h1 : ((K:ℂ)-I*p) ≠ 0 := fun h => by have hh := congrArg Complex.re h; simp at hh; linarith
  have h2 : ((K:ℂ)-I*(-p)) ≠ 0 := fun h => by have hh := congrArg Complex.re h; simp at hh; linarith [(abs_lt.mp hd).2]
  have eq : ((K:ℂ)-I*p)*((K:ℂ)-I*(-p))=(K:ℂ)^2+p^2 := by linear_combination -p^2*Complex.I_sq
  have hK : (K:ℂ)^2+p^2≠0 := eq ▸ mul_ne_zero h1 h2
  simp_rw [← freeExitWave_eq _ _ _ _ hp,freeExitWave,add_mul]
  rw [integral_add (exterior_integrable N p L a K H1) (exterior_integrable M (-p) L a K H2),
    exteriorIntegral_eq N p L a K H1,exteriorIntegral_eq M (-p) L a K H2]
  change _+(A*((K:ℂ)*u+v)/((K:ℂ)^2+p^2)) = _+(N*A/((K:ℂ)-I*p)+M*A/((K:ℂ)-I*(-p)))
  congr 1
  have hsub : N+M=u := by dsimp [N,M]; ring
  have hdif : I*p*(N-M)=v := by dsimp [N,M]; field_simp [I_ne_zero,hp]; ring
  rw [div_add_div _ _ h1 h2,eq]
  apply congrArg (fun t : ℂ => t/((K:ℂ)^2+p^2))
  linear_combination -(A*(K:ℂ))*hsub-A*hdif

end ABCFormal.CapWave
