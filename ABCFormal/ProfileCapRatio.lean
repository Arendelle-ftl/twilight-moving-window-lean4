import ABCFormal.ProfileCap

/-! Scale-free ratios for a fully capped initial state. Its value at the
exit can be exponentially small; it cancels exactly from the two overlaps. -/
noncomputable section
namespace ABCFormal.ProfileCap
open Set Filter Complex Metric
open scoped Topology

/-- Quotient of the threshold overlap by its continuation to the moving
resonance. Applied to the cap boundary numerator, `matching` is precisely
the twice integrated Lagrange identity. The arbitrary prefactor may tend
to zero at any rate, and the cap and resonance require no uniform gap. -/
theorem threshold_to_pole_overlap {ι : Type*} {l : Filter ι} [l.NeBot]
    {F J : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} {E : ℂ}
    {p e Q w : ι → ℂ} (hU : IsOpen U) (hU0 : (0:ℂ) ∈ U) (hUE : E ∈ U)
    (hE : E ≠ 0) (hder : deriv f E ≠ 0)
    (hF : TendstoLocallyUniformlyOn F f l U) (hh : ∀ᶠ q in l, DifferentiableOn ℂ (F q) U)
    (hp : Tendsto p l (𝓝 E)) (he : Tendsto e l (𝓝 E)) (hpne : ∀ᶠ q in l, p q ≠ e q)
    (hcap : ∀ᶠ q in l, F q (e q) = 0)
    (hQ : Tendsto (fun q => (Q q)⁻¹) l (𝓝 0)) (hQne : ∀ᶠ q in l, Q q ≠ 0)
    (hw : ∀ᶠ q in l, w q ≠ 0)
    (matching : ∀ᶠ q in l, ∀ z ∈ ({0,p q}:Set ℂ),
      (e q-z)*(Q q+z)*J q z=w q*F q z) :
    Tendsto (fun q => J q 0 / J q (p q)) l (𝓝 ((f 0/(0-E))/deriv f E)) := by
  let s : ι → ℂ := fun q => F q (p q)/(p q-e q)
  have hs : Tendsto s l (𝓝 (deriv f E)) := by
    apply (moving_divided_difference hU hUE hF hh he hp hpne).congr'
    filter_upwards [hcap] with q hq
    simp [s,hq]
  have hs0 : Tendsto (fun q => F q 0/(0-e q)) l (𝓝 (f 0/(0-E))) :=
    (hF.tendsto_at hU0).div (tendsto_const_nhds.sub he) (by simpa)
  have hscale : Tendsto (fun q => 1+p q*(Q q)⁻¹) l (𝓝 (1:ℂ)) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds (x:=(1:ℂ)) |>.add (hp.mul hQ)
  have hc := (hs0.div hs hder).mul hscale
  rw [mul_one] at hc
  apply hc.congr'
  filter_upwards [matching,hw,hQne,hpne,he.eventually_ne hE,hs.eventually_ne hder,
    hscale.eventually_ne (one_ne_zero : (1:ℂ)≠0)] with q hJ hw hQ hp hene hs hsc
  have hz0 := hJ 0 (by simp)
  have hzp := hJ (p q) (by simp)
  have hfe : F q (p q) ≠ 0 := by
    exact fun h => hs (by simp [s,h])
  have hd : p q-e q ≠ 0 := sub_ne_zero.mpr hp
  have hd' : e q-p q ≠ 0 := sub_ne_zero.mpr hp.symm
  have hg : Q q+p q ≠ 0 := fun h => by
    apply hsc
    field_simp
    linear_combination h
  have hJp : J q (p q) ≠ 0 := fun h => (mul_ne_zero hw hfe) (by simpa [h] using hzp.symm)
  have zeroEq : J q 0=(w q*F q 0)/(e q*Q q) := by
    apply (eq_div_iff (mul_ne_zero hene hQ)).mpr
    simpa only [sub_zero,add_zero,mul_comm (J q 0)] using hz0
  have poleEq : J q (p q) = w q*F q (p q)/((e q-p q)*(Q q+p q)) := by
    apply (eq_div_iff (mul_ne_zero hd' hg)).mpr
    rw [mul_comm]
    exact hzp
  rw [zeroEq,poleEq]
  dsimp only [s, Pi.div_apply]
  field_simp [hQ,hw,hene,hfe,hd,hd',hg]; ring

end ABCFormal.ProfileCap
