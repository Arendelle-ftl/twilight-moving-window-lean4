import ABCFormal.CapSpectrumProjection
import ABCFormal.CapSpectrumIdentity

/-! At an actual rectangular Dirichlet pole the analytically continued full
source integral against the regular wave is exactly its integral against the
outgoing wave divided by its initial slope. All three spatial regions,
including the semi-infinite exit, are present. -/
noncomputable section
namespace ABCFormal.CapWave
open Set Filter MeasureTheory Twilight Complex Square OffsetResidue OffsetResult OffsetBranch
open scoped Topology Interval

private theorem shifted_interface (p K L y : ℂ) (hn : K≠0) :
    Complex.cosh (K*y)*interfaceValue p K L+sinhOverK K y*interfaceSlope p K L =
      interfaceValue p K (L-y) ∧
    K^2*sinhOverK K y*interfaceValue p K L+Complex.cosh (K*y)*interfaceSlope p K L =
      interfaceSlope p K (L-y) := by
  simp only [interfaceValue,interfaceSlope,sinhOverK,ite_eq_right hn,mul_sub,
    Complex.cosh_sub,Complex.sinh_sub]
  constructor <;> field_simp <;> ring

theorem wellD_eq_cos (s : ℝ) (k : ℂ) (y : ℝ) :
    wellD s y (k^2+(s:ℂ)^2)=Complex.cos (k*y) := by
  have hK : (k*I)^2=(s:ℂ)^2-(k^2+(s:ℂ)^2) := by rw [mul_pow,Complex.I_sq]; ring
  rw [wellD,energyBarrierCosine_eq _ hK,show k*I*y=(k*y)*I by ring,Complex.cosh_mul_I]

def Uc (s b y : ℝ) (z : ℂ) :=
  wellD b y z*wellD s 1 z + well b y z*(((s:ℂ)^2-z)*well s 1 z)
def Vc (s b y : ℝ) (z : ℂ) :=
  ((b:ℂ)^2-z)*well b y z*wellD s 1 z + wellD b y z*(((s:ℂ)^2-z)*well s 1 z)

theorem jost_barrier_data {s b L : ℝ} {k : ℂ} (hq : 0<capHeight s b) (hk : k≠0)
    (hr : scaledBarrierRoot (parameters s L b k).1.1 k≠0)
    (hr1 : scaledBarrierRoot (parameters s L b k).1.1 k+1≠0) (y : ℝ) :
    let v := parameters s L b k
    let r := scaledBarrierRoot v.1.1 k
    let K := r/v.1.1
    let p := exterior s k
    let z := k^2+(s:ℂ)^2
    let F := scaledOffset s L v
    let D := k*waveSin s L v
    let N := exitWave v.1.1 r k L
    (F*Uc s b y z+D*U s b y z = N*interfaceValue p K ((L:ℂ)-y)) ∧
    (F*Vc s b y z+D*V s b y z = N*interfaceSlope p K ((L:ℂ)-y)) := by
  let q : ℂ := capHeight s b
  let σ := 1/q
  let v := parameters s L b k
  let r := scaledBarrierRoot σ k
  let K := r/σ
  let p := exterior s k
  let z := k^2+(s:ℂ)^2
  let N := exitWave σ r k L
  let F := scaledOffset s L v
  let D := k*waveSin s L v
  have hq0 : q≠0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hσ : σ≠0 := one_div_ne_zero hq0
  have Hσ : v=((σ,Complex.exp (-2*(L:ℂ)/σ)),k) := by
    unfold v parameters σ q capHeight
    simp only [one_div,div_inv_eq_mul]
  have hq2 : q^2=(b:ℂ)^2-(s:ℂ)^2 := by
    dsimp [q,capHeight]
    exact_mod_cast Real.sq_sqrt (Real.sqrt_pos.mp hq).le
  have hK : K^2=(b:ℂ)^2-z := by
    dsimp only [K,r,z,σ]
    rw [div_pow,scaledBarrierRoot_sq]
    field_simp [hq0]
    linear_combination hq2
  have hKn : K≠0 := div_ne_zero hr hσ
  have Ht := physical_terminal_data (σ:=σ) (k:=k) s L hσ hr hr1
  rw [←Hσ] at Ht
  obtain ⟨hA,hB⟩ := Ht
  have hkz : k^2=z-(s:ℂ)^2 := by dsimp [z]; ring
  have ho : F*wellD s 1 z + D*well s 1 z = N*interfaceValue p K L := by
    rw [well_eq_sin hkz hk,wellD_eq_cos,Complex.ofReal_one,mul_one]
    change scaledOffset s L v*Complex.cos k + (k*waveSin s L v)*(Complex.sin k/k)=_
    rw [← waveCos_eq]
    dsimp only [waveSin]
    change _ = normalization σ k L*interfaceValue p K L
    rw [←hA,show v.2=k from rfl]
    field_simp [hk]
    linear_combination waveA s L v*(Complex.sin_sq_add_cos_sq k)
  have hv : F*(((s:ℂ)^2-z)*well s 1 z) + D*wellD s 1 z = N*interfaceSlope p K L := by
    rw [well_eq_sin hkz hk,wellD_eq_cos,Complex.ofReal_one,mul_one]
    change scaledOffset s L v*(((s:ℂ)^2-z)*(Complex.sin k/k))+(k*waveSin s L v)*Complex.cos k=_
    rw [← waveCos_eq]
    dsimp only [waveSin,z]
    change _=normalization σ k L*interfaceSlope p K L
    rw [← hB,show v.2=k from rfl]
    field_simp [hk]
    linear_combination -(k^2*waveB s L v)*(Complex.sin_sq_add_cos_sq k)
  have hCy : wellD b y z = Complex.cosh (K*y) := energyBarrierCosine_eq _ hK
  have hSy : well b y z = sinhOverK K y := energyBarrierSine_eq _ hK
  have hsh := shifted_interface p K L y hKn
  change F*Uc s b y z+D*U s b y z=N*interfaceValue p K ((L:ℂ)-y) ∧
    F*Vc s b y z+D*V s b y z=N*interfaceSlope p K ((L:ℂ)-y)
  simp only [Uc,Vc,U,V,hCy,hSy,← hK]
  constructor
  · linear_combination Complex.cosh (K*y)*ho+sinhOverK K y*hv+N*hsh.1
  · linear_combination K^2*sinhOverK K y*ho+Complex.cosh (K*y)*hv+N*hsh.2

theorem exit_canonical_wronskian (s b L : ℝ) (z : ℂ) :
    Uc s b L z*V s b L z - Vc s b L z*U s b L z = 1 := by
  have w : wellD s 1 z^2-((s:ℂ)^2-z)*well s 1 z^2=1 := energyBarrier_determinant _ _
  have t : wellD b L z^2-((b:ℂ)^2-z)*well b L z^2=1 := energyBarrier_determinant _ _
  unfold Uc Vc U V
  linear_combination w+((wellD s 1 z)^2-((s:ℂ)^2-z)*(well s 1 z)^2)*t

theorem jost_exit_data {s b L : ℝ} {k : ℂ} (hq : 0<capHeight s b) (hk : k≠0)
    (hr : scaledBarrierRoot (parameters s L b k).1.1 k≠0)
    (hr1 : scaledBarrierRoot (parameters s L b k).1.1 k+1≠0) :
    let v := parameters s L b k
    let z := k^2+(s:ℂ)^2
    let D := k*waveSin s L v
    let F := scaledOffset s L v
    let N := exitWave v.1.1 (scaledBarrierRoot v.1.1 k) k L
    F*Uc s b L z+D*U s b L z = N ∧ F*Vc s b L z+D*V s b L z = N*(I*exterior s k) := by
  have H := jost_barrier_data hq hk hr hr1 L
  simpa [interfaceValue,interfaceSlope,sinhOverK] using H

theorem jost_wall_exit {s b L : ℝ} {k : ℂ} (hq : 0<capHeight s b) (hk : k≠0)
    (hr : scaledBarrierRoot (parameters s L b k).1.1 k≠0)
    (hr1 : scaledBarrierRoot (parameters s L b k).1.1 k+1≠0) :
    let v := parameters s L b k
    let z := k^2+(s:ℂ)^2
    let N := exitWave v.1.1 (scaledBarrierRoot v.1.1 k) k L
    scaledOffset s L v = N*(V s b L z-I*exterior s k*U s b L z) := by
  let v := parameters s L b k
  let z := k^2+(s:ℂ)^2
  obtain ⟨h1,h2⟩ := jost_exit_data hq hk hr hr1
  linear_combination V s b L z*h1-U s b L z*h2-scaledOffset s L v*exit_canonical_wronskian s b L z

set_option maxHeartbeats 900000 in
theorem poleSpectrum_eq {s b L a Kc : ℝ} {k : ℂ} (hq : 0<capHeight s b) (hk : k≠0)
    (hr : scaledBarrierRoot (parameters s L b k).1.1 k≠0)
    (hr1 : scaledBarrierRoot (parameters s L b k).1.1 k+1≠0)
    (hz : scaledOffset s L (parameters s L b k)=0)
    (hH : waveSin s L (parameters s L b k)≠0) (hd : |(exterior s k).im|<Kc) :
    capSpectrum s b L a Kc (k^2+(s:ℂ)^2)=
      totalAtPole s L a Kc (parameters s L b k)/(k*waveSin s L (parameters s L b k)) := by
  let v := parameters s L b k
  let σ := v.1.1
  let r := scaledBarrierRoot σ k
  let p := exterior s k
  let N := exitWave σ r k L
  let A := ((Real.sin a*Real.exp (-(Kc*L)):ℝ):ℂ)
  let D := k*waveSin s L v
  let z := k^2+(s:ℂ)^2
  have hσ : σ≠0 := one_div_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne')
  have hD : D≠0 := mul_ne_zero hk hH
  have hW (y : ℝ) : D*well s y z=waveSin s L v*Complex.sin (k*y) := by
    rw [well_eq_sin (k:=k) (by dsimp [z]; ring) hk]
    dsimp [D]; field_simp
  have hpair (y : ℝ) := jost_barrier_data hq hk hr hr1 y
  have hB (y : ℝ) : D*U s b y z=barrierWave σ r k p L y := by
    have he := (hpair y).1
    rw [hz,zero_mul,zero_add] at he
    exact he.trans (barrierWave_matches (σ:=σ) (r:=r) (k:=k) (p:=p) (L:=(L:ℂ)) hσ hr y).symm
  have hBL : D*U s b L z=N := by rw [hB,barrierWave_exit]
  have hVL : D*V s b L z=N*(I*p) := by
    have he := (hpair L).2
    rw [hz,zero_mul,zero_add,sub_self] at he
    simpa [interfaceSlope,sinhOverK] using he
  have hdom : 0<Kc+p.im := by linarith [(abs_lt.mp hd).1]
  have heq : ((Kc:ℂ)-I*p)*((Kc:ℂ)+I*p)=(Kc:ℂ)^2+z := by
    have hp : p^2=z := exterior_sq s k
    linear_combination -(p^2)*Complex.I_sq+hp
  have hm : (Kc:ℂ)-I*p≠0 := fun h => by have H := congrArg Complex.re h; simp at H; linarith
  have hp : (Kc:ℂ)+I*p≠0 := fun h => by have H := congrArg Complex.re h; simp at H; linarith [(abs_lt.mp hd).2]
  have hcore : D*capFinite s b L a Kc z = waveSin s L v*twoSines k a+
      ∫ y : ℝ in (0)..L, barrierWave σ r k p L y*((Real.sin a*Real.exp (-(Kc*y)):ℝ):ℂ) := by
    unfold capFinite twoSines
    rw [mul_add,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_const_mul]
    apply congrArg₂ ((· + ·) : ℂ → ℂ → ℂ)
    · apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [←mul_assoc,hW]
      push_cast
      ring
    · apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      rw [←mul_assoc,hB]
  have hext : D*(A*((Kc:ℂ)*U s b L z+V s b L z)/((Kc:ℂ)^2+z))=N*A/((Kc:ℂ)-I*p) := by
    have hnum : D*(A*((Kc:ℂ)*U s b L z+V s b L z))=(N*A)*((Kc:ℂ)+I*p) := by
      linear_combination A*((Kc:ℂ)*hBL+hVL)
    rw [←mul_div_assoc,hnum,←heq,mul_div_mul_right _ _ hp]
  apply (eq_div_iff hD).mpr
  rw [mul_comm]
  change D*(capFinite s b L a Kc z+A*((Kc:ℂ)*U s b L z+V s b L z)/((Kc:ℂ)^2+z))=_
  rw [mul_add,hcore,hext]
  change _=waveSin s L v*twoSines k a+((∫ y : ℝ in (0)..L, barrierWave σ r k p L y*
    ((Real.sin a*Real.exp (-(Kc*y)):ℝ):ℂ))+(∫ y in Ioi (0:ℝ),(N*Complex.exp (I*p*y))*
      ((Real.sin a*Real.exp (-(Kc*L))*Real.exp (-(Kc*y)):ℝ):ℂ)))
  rw [exteriorIntegral_eq N p L a Kc hdom]
  ring

end ABCFormal.CapWave
