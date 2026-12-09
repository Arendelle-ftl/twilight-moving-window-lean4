import ABCFormal.PoschlPhysicalDensity
import ABCFormal.PoschlCapTransform

/-! For an exponentially localized source, the continuum survival density
is the double spatial integral of the jump of the outgoing Dirichlet Green
kernel on the entire half-line, at every positive physical energy. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex MeasureTheory
open scoped Topology

def greenProjection (g B : ℝ) (ψ : ℝ→ℝ) (p : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 0, ∫ y : ℝ in Ioi 0, (ψ x:ℂ)*(ψ y:ℂ)*
    (canonicalGreen g B p x y-canonicalGreen g B (-p) x y)/(2*(Real.pi:ℂ)*I)

theorem full_density_eq_green {g : ℝ} (hg : 0≤g) (B : ℝ) {u : ℝ→ℝ} (hu : Continuous u)
    (hU : IntegrableOn (fun x => Real.exp x*‖u x‖) (Ioi 0)) {p : ℝ} (hp : 0<p) :
    jostPairDensity g B (fullWaveProjection g B u) (p:ℂ) = greenProjection g B u (p:ℂ) := by
  have hpi : |(p:ℂ).im|<1/2 := by norm_num
  have hp0 : (p:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hj := rightJost_ne_real hg B p 0
  have hm : rightJost g B (-(p:ℂ)) 0≠0 := by simpa using rightJost_ne_real hg B (-p) 0
  let a := fun x : ℝ => (jostTransfer g B).s ((p:ℂ)^2) x*(u x:ℂ)
  let k := (p:ℂ)/((Real.pi:ℂ)*rightJost g B p 0*rightJost g B (-(p:ℂ)) 0)
  have hxy (x y : ℝ) :
      (u x:ℂ)*(u y:ℂ)*(canonicalGreen g B (p:ℂ) x y-canonicalGreen g B (-(p:ℂ)) x y)/
        (2*(Real.pi:ℂ)*I) = a x*(k*a y) := by
    rw [canonical_green_jump hg B x y hpi hp0 hj hm]
    unfold a k
    field_simp [hj,hm,I_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hnumeq :
      rightJost g B (-(p:ℂ)) 0*fullWaveProjection g B u (p:ℂ)
          -rightJost g B (p:ℂ) 0*fullWaveProjection g B u (-(p:ℂ)) =
        (2*I*(p:ℂ))*(∫ x in Ioi (0:ℝ),a x) := by
    have hf := fullWave_integrable hg B hu hU (p:=(p:ℂ)) (by norm_num)
    have hfm := fullWave_integrable hg B hu hU (p:=-(p:ℂ)) (by norm_num)
    unfold fullWaveProjection
    rw [← integral_const_mul,← integral_const_mul,← integral_sub (hf.const_mul _) (hfm.const_mul _),
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    have h := pairRegular_eq_transfer hg B x hpi hp0
    unfold pairRegular at h
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hp0)] at h
    dsimp [a]
    linear_combination (u x:ℂ)*h
  unfold greenProjection jostPairDensity
  simp_rw [hxy,integral_const_mul,integral_mul_const]
  rw [hnumeq,mul_pow,mul_pow,mul_pow,I_sq]
  unfold k
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hp0,hj,hm,hπ]
  ring_nf

/-- Both real-energy Fourier integrals agree for every time. -/
theorem fullFourier_eq_green {g : ℝ} (hg : 0≤g) (B : ℝ) {u : ℝ→ℝ} (hu : Continuous u)
    (hU : IntegrableOn (fun x => Real.exp x*‖u x‖) (Ioi 0)) (t : ℝ) :
    fullFourier (fun z => jostPairDensity g B (fullWaveProjection g B u) (rootEnergy z)) t =
      ∫ e : ℝ in Ioi 0, exp (-I*(e:ℂ)*t)*greenProjection g B u (Real.sqrt e:ℂ) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro e he
  have hroot : rootEnergy (e:ℂ)=(Real.sqrt e:ℂ) := by
    rw [rootEnergy,Real.sqrt_eq_rpow,Complex.ofReal_cpow (le_of_lt he)]; push_cast; rfl
  dsimp only
  rw [hroot,full_density_eq_green hg B hu hU (Real.sqrt_pos.mpr he)]

end ABCFormal.PoschlSeries
