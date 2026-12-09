import ABCFormal.MovingBottomUniform
import ABCFormal.MovingLow
import ABCFormal.MovingHighStrip
import ABCFormal.MovingContour

noncomputable section
namespace ABCFormal.MovingBottom
open Set Filter Complex MeasureTheory ProfileBox ProfileModel ProfileModel.Barrier
open scoped Topology

private theorem bounds_of_norm {z:ℂ} {k:ℝ} (hk : 0<k) (h : 1/k≤‖z‖) :
    z≠0 ∧ ‖z⁻¹‖≤k := by
  have hz := (one_div_pos.mpr hk).trans_le h
  refine ⟨norm_pos_iff.mp hz,?_⟩
  rw [norm_inv,←one_div,div_le_iff₀ hz]
  simpa only [mul_comm] using (div_le_iff₀ hk).mp h

theorem full_inverse (B : Barrier) {P:ℝ→ℂ} (hp : B.GroundPole P) :
    ∀ᶠ q in atTop, ∀ E≥0, pairBound B q (bottom E (2*Gamma P q)) (B.K q^2) := by
  let w := 4*(freq B.a)^3/B.a
  have hw : 0<w := div_pos (mul_pos (by norm_num) (pow_pos (freq_pos B.well_pos) _)) B.well_pos
  obtain ⟨M,C,hM,hC,hhi⟩ := MovingHigh.jost_strip B P w hw hp.width
  obtain ⟨c,hc,hlo⟩ := (MovingLow.compact_strip B hp M).1
  filter_upwards [hhi,hlo,B.K_top.eventually_ge_atTop 1,B.K_top.eventually_ge_atTop (2*C),
    B.K_top.eventually_ge_atTop (1/c),width_bounds B hp] with q hhi hlo hK hK₂ hK₃ hδ E hE
  let z := bottom E (2*Gamma P q)
  have hr : z.re=E := bottom_re _ _
  have hi : z.im = -2*Gamma P q := by simp only [z,bottom_im,neg_mul]
  have hKp := zero_lt_one.trans_le hK
  suffices H : 1/(B.K q^2) ≤ ‖B.jost q (rootEnergy z)‖ ∧
      1/(B.K q^2) ≤ ‖B.jost q (-rootEnergy z)‖ by
    obtain ⟨a,b⟩ := bounds_of_norm (sq_pos_of_pos hKp) H.1
    obtain ⟨d,e⟩ := bounds_of_norm (sq_pos_of_pos hKp) H.2
    exact ⟨a,d,b,e⟩
  by_cases h : E≤M
  · have H := hlo z (hr ▸ hE) (hr ▸ h) hi
    have hck : 1≤c*B.K q := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hK₃
    have bound (v:ℝ) (hv : c≤B.K q*v) : 1/(B.K q^2) ≤ v := by
      apply (div_le_iff₀ (sq_pos_of_pos hKp)).mpr
      calc _ ≤ c*B.K q := hck
           _ ≤ (B.K q*v)*B.K q := mul_le_mul_of_nonneg_right hv hKp.le
           _ = _ := by ring
    exact ⟨bound _ H.1,bound _ H.2⟩
  have hM' := le_of_not_ge h
  have hs : 1≤Real.sqrt z.re := (Real.le_sqrt zero_le_one (hr ▸ hE)).mpr (by rw [one_pow,hr]; exact hM.trans hM')
  have Ha := hhi z (hr ▸ hM') (by rw [hi,neg_mul,abs_neg,abs_of_pos hδ.1])
  have hden : C*(1+B.K q/Real.sqrt z.re) ≤ B.K q^2 := by
    calc _ ≤ C*(1+B.K q) := mul_le_mul_of_nonneg_left (add_le_add_right (div_le_self hKp.le hs) _) hC.le
         _ ≤ C*(2*B.K q) := mul_le_mul_of_nonneg_left (by linarith only [hK]) hC.le
         _ = (2*C)*B.K q := by ring
         _ ≤ B.K q^2 := by rw [pow_two];exact mul_le_mul_of_nonneg_right hK₂ hKp.le
  have hd0 : 0<C*(1+B.K q/Real.sqrt z.re) := by positivity
  have inv := one_div_le_one_div_of_le hd0 hden
  exact ⟨inv.trans Ha.1,inv.trans Ha.2⟩

end ABCFormal.MovingBottom

namespace ABCFormal.ProfileModel.Barrier
open Set Filter Complex MeasureTheory ProfilePoleCap MovingBottom MovingContour
open scoped Topology

private theorem bottom_eq (E d : ℝ) : pt E (-d)=bottom E d := by simp [pt,bottom,sub_eq_add_neg]

theorem bottom_box (B : Barrier) {P : ℝ→ℂ} (hp : B.GroundPole P) :
    ∀ᶠ q in atTop, ∀ x∈Icc 0 B.a,
      (∫ E in Ioi (0:ℝ), ‖rootEnergy (pt E (-(2*Gamma P q)))*B.multiplier q x (pt E (-(2*Gamma P q)))‖) ≤ B.K q^8 := by
  obtain ⟨k,hk⟩ := B.exists_capped_ground 1 zero_lt_one
  filter_upwards [uniform_of_inverse B hp zero_lt_one hk (full_inverse B hp)] with q hq x hx
  simpa only [bottom_eq] using (hq x hx).1

theorem bottom_cap (B : Barrier) {P : ℝ→ℂ} (hp : B.GroundPole P)
    {vc : ℝ} (hvc : 0<vc) {k : ℝ→ℝ} (g : B.CappedGround vc k) :
    let e := fun q => k q^2
    let h := fun q => rootH vc q (k q)
    ∀ᶠ q in atTop, ∀ x∈Icc 0 B.a,
      (∫ E in Ioi (0:ℝ), ‖rootEnergy (pt E (-(2*Gamma P q)))*B.capMultiplier e h q x (pt E (-(2*Gamma P q)))‖) ≤ B.K q^8 := by
  filter_upwards [uniform_of_inverse B hp hvc g (full_inverse B hp)] with q hq x hx
  simpa only [bottom_eq] using (hq x hx).2

end ABCFormal.ProfileModel.Barrier
