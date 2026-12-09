import ABCFormal.PaperOffsetCapResolvent

/-! The scalar resolvent obtained by pairing the explicit three-region
solution with the same complete cap. The two sheets have an exact jump. -/
noncomputable section
namespace ABCFormal.PaperOffset.CapSolve
open Complex Filter Set MeasureTheory Twilight CapWave MovingGreen
open scoped Topology Interval ENNReal

def finiteMass (L a h : ℝ) : ℂ :=
  (∫ x : ℝ in (0)..1, (Real.sin (a*x):ℂ)^2)+
  (∫ x : ℝ in (0)..L, ((Real.sin a*Real.exp (-(h*x)):ℝ):ℂ)^2)

def scalar (s b L a h : ℝ) (p : ℂ) : ℂ :=
  (A (E s a) (p^2)*finiteMass L a h+
   B h (p^2)*exitValue L a h^2/(2*(h:ℂ))+
   C s b L a h p * capFinite s b L a h (p^2)+
   D s b L a h p*exitValue L a h/((h:ℂ)-I*p)) /
    (Real.sqrt (capNormSq a h):ℂ)^2

private theorem jump_algebra {v u h p c a b jp jm : ℂ}
    (hp : v-I*p*u≠0) (hm : v+I*p*u≠0)
    (h1 : h-I*p≠0) (h2 : h+I*p≠0) :
    let cp := (h+I*p)*(a-b)*c/(v-I*p*u)
    let cm := (h-I*p)*(a-b)*c/(v+I*p*u)
    let dp := cp*u+(a-b)*c
    let dm := cm*u+(a-b)*c
    (jp+cp*jm+dp*c/(h-I*p))-(jp+cm*jm+dm*c/(h+I*p)) =
      2*I*p/((v-I*p*u)*(v+I*p*u))*((a-b)*c*(h*u+v))*
        (jm+c*(h*u+v)/((h-I*p)*(h+I*p))) := by
  dsimp only
  field_simp [hp,hm,h1,h2]; ring

/-- On a common continuation domain, subtracting the two full scalar
matrix elements gives the actual threshold-density jump. -/
theorem scalar_jump {s b L a h : ℝ} (hh : 0<h)
    (hdisp : b^2-h^2=a^2+s^2) (hmatch : a*Real.cos a = -h*Real.sin a)
    {p : ℂ} (he : E s a-p^2≠0)
    (h1 : (h:ℂ)-I*p≠0) (h2 : (h:ℂ)+I*p≠0)
    (hF : Square.delta s b L (p^2)≠0) :
    scalar s b L a h p-scalar s b L a h (-p) =
      2*(Real.pi:ℂ)*I*p*capSurvivalFactor s b L a h (p^2) := by
  let z := p^2
  let e := E s a
  let c := exitValue L a h
  let u := Square.U s b L z
  let v := Square.V s b L z
  let M := (Real.sqrt (capNormSq a h):ℂ)^2
  have factor : ((h:ℂ)-I*p)*((h:ℂ)+I*p)=(h:ℂ)^2+z := by dsimp [z]; linear_combination -(p^2)*I_sq
  have hn : (h:ℂ)^2+z≠0 := factor ▸ mul_ne_zero h1 h2
  have det : (v-I*p*u)*(v+I*p*u)=Square.delta s b L z := Square.determinant_pair _ _ _ rfl
  have hd := mul_ne_zero_iff.mp (det ▸ hF)
  have hA : A e z-B h z=(b:ℂ)^2/((e-z)*((h:ℂ)^2+z)) := by
    have H : (b:ℂ)^2-(h:ℂ)^2=e := by dsimp [e,E]; exact_mod_cast hdisp
    dsimp [A,B]
    have he' : e-z≠0 := he
    rw [sub_neg_eq_add,← one_div,←one_div,div_add_div _ _ he' hn]
    congr 1; linear_combination -H
  have hS : (A e z-B h z)*c*((h:ℂ)*u+v)=capSpectrum s b L a h z := by
    have H := capSpectrum_identity (L:=L) hh hdisp hmatch z hn
    change (e-z)*((h:ℂ)^2+z)*capSpectrum s b L a h z=(b:ℂ)^2*c*((h:ℂ)*u+v) at H
    rw [hA,div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_eq_iff (mul_ne_zero he hn)).mpr
    linear_combination -H
  let j := A e z * finiteMass L a h + B h z*c^2/(2*(h:ℂ))
  have hj := jump_algebra (a:=A e z) (b:=B h z) (jp:=j) (jm:=capFinite s b L a h z)
    (c:=c) hd.1 hd.2 h1 h2
  dsimp only at hj
  rw [det,hS,factor] at hj
  change _ = _*capSpectrum s b L a h z*capSpectrum s b L a h z at hj
  have hj' : (scalar s b L a h p-scalar s b L a h (-p))=
      (2*I*p/Square.delta s b L z*capSpectrum s b L a h z*capSpectrum s b L a h z)/M := by
    unfold scalar
    rw [←sub_div]
    apply congrArg (·/M)
    simp only [C,D,neg_sq,mul_neg,neg_mul,sub_neg_eq_add,← sub_eq_add_neg,j,z,e,c,u,v] at *
    exact hj
  rw [hj']
  unfold capSurvivalFactor
  change _=2*(Real.pi:ℂ)*I*p*(capSpectrum s b L a h z^2/((Real.pi:ℂ)*Square.delta s b L z*M))
  have hpi := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hm : M=0
  · simp [hm]
  have hd0 : Square.delta s b L z≠0 := hF
  field_simp [hpi,hm,hd0]

end ABCFormal.PaperOffset.CapSolve
