import ABCFormal.PoschlCapExterior
import ABCFormal.PoschlComparison

/-! The exponentially weighted exterior overlap has a 1/q boundary
prefactor. For B=log(cq) the remaining exp(B/2) still gives decay. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace ABCFormal.PoschlSeries

theorem cap_weighted_exterior {u v ψ : ℝ → ℝ} {q m B : ℝ}
    (hs : ABCFormal.DirichletZeroSolution (fun x => q^2/cosh (x-B)^2) u v)
    (hq : 4 ≤ q) (hm : q-1 ≤ m) (hB : 0 ≤ B) (hp : 0 ≤ ψ B)
    (hψc : Continuous ψ) (htail : ∀ x, B ≤ x → ψ x = ψ B*exp (-m*(x-B))) :
    IntegrableOn (fun x => exp (x/2)*u x*ψ x) (Ioi B) ∧
      (∫ x in Ioi B, exp (x/2)*u x*ψ x) ≤
        8*exp 4*exp (B/2)/q*((v B+m*u B)*ψ B) := by
  have hV (x : ℝ) (_ : 0 ≤ x) : 0 ≤ q^2/cosh (x-B)^2 := by positivity
  have hu x (hx : 0 ≤ x) := hx.trans (hs.lower_bounds hV x hx).1
  have hv x (hx : 0 ≤ x) := zero_le_one.trans (hs.lower_bounds hV x hx).2
  have hq0 : 0 < q := by linarith
  have hY : (u B+v B/q)*ψ B ≤ (2/q)*((v B+m*u B)*ψ B) := by
    rw [←mul_assoc (2/q)]
    apply mul_le_mul_of_nonneg_right _ hp
    rw [div_mul_eq_mul_div,le_div_iff₀ hq0,add_mul,div_mul_cancel₀ _ hq0.ne']
    nlinarith [mul_nonneg (show 0≤2*m-q by linarith) (hu B hB),hv B hB]
  let C := 2*exp 4*((2/q)*((v B+m*u B)*ψ B))*exp B
  have hmj (x : ℝ) (hx : B ≤ x) : exp (x/2)*u x*ψ x ≤ C*exp ((-(1:ℝ)/2)*x) := by
    rw [htail x hx]
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (cap_exterior_data_bound hs hq hm hB hx) hp) (exp_pos (x/2)).le
    have h1 : exp (x/2)*u x*(ψ B*exp (-m*(x-B))) ≤
        (2*exp 4)*((u B+v B/q)*ψ B)*(exp (x/2)*exp (-(x-B))) := by nlinarith only [hh]
    apply h1.trans
    have h2 : exp (x/2)*exp (-(x-B)) = exp B * exp ((-(1:ℝ)/2)*x) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [h2]
    change _ ≤ ((2*exp 4)*_ * exp B)*_
    rw [mul_assoc ((2*exp 4)*_)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by positivity)) (by positivity)
  have he := (integrableOn_exp_mul_Ioi (by norm_num : -(1:ℝ)/2<0) B).const_mul C
  have hc := (((by fun_prop : Continuous (fun x : ℝ => exp (x/2))).continuousOn.mul
    (hs.u_cont.mono (show Ioi B ⊆ Ici 0 from fun x hx => hB.trans hx.le))).mul hψc.continuousOn)
  have hpos (x : ℝ) (hx : B ≤ x) : 0 ≤ exp (x/2)*u x*ψ x := by
    rw [htail x hx]
    exact mul_nonneg (mul_nonneg (exp_pos _).le (hu x (hB.trans hx))) (mul_nonneg hp (exp_pos _).le)
  have hi : IntegrableOn (fun x => exp (x/2)*u x*ψ x) (Ioi B) := by
    apply he.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (hpos x hx.le)]
    exact hmj x hx.le
  refine ⟨hi,?_⟩
  apply (integral_mono_ae hi he (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact hmj x hx.le)).trans_eq
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : -(1:ℝ)/2<0)]
  dsimp [C]
  have e : exp B*exp ((-(1:ℝ)/2)*B) = exp (B/2) := by rw [← exp_add]; congr 1;ring
  rw [← e]
  ring

/-- The complex pole mode follows the same tail estimate. -/
theorem capped_pole_exterior {q m B : ℝ} {ψ : ℝ → ℝ} (hq : 4 ≤ q) (hm : q-1 ≤ m)
    (hB : 0 ≤ B) (hψc : Continuous ψ) (hψ : ∀ x, 0 ≤ x → 0 ≤ ψ x)
    (htail : ∀ x, B ≤ x → ψ x=ψ B*exp (-m*(x-B))) {p : ℂ} (hp : ‖p‖≤1/2) (hp0 : p≠0)
    {v : ℝ → ℝ} (hs : ABCFormal.DirichletZeroSolution (fun x => q^2/cosh (x-B)^2)
        (fun x => (regularValue (q^2) B 0 x).re) v) :
    IntegrableOn (fun x => pairRegular (q^2) B p x*(ψ x:ℂ)) (Ioi B) ∧
      (∫ x in Ioi B, ‖pairRegular (q^2) B p x*(ψ x:ℂ)‖) ≤
        8*exp 4*exp (B/2)/q*((v B+m*(regularValue (q^2) B 0 B).re)*ψ B) := by
  obtain ⟨hi,hc⟩ := cap_weighted_exterior hs hq hm hB (hψ B hB) hψc htail
  obtain ⟨_,_,_,hd⟩ := pairRegular_spatial_IVP (sq_nonneg q) hp hp0 B
  have hcont := (continuous_iff_continuousAt.mpr (fun x => (hd x).1.continuousAt)).mul (Complex.continuous_ofReal.comp hψc)
  have hb : ∀ᵐ x ∂volume.restrict (Ioi B), ‖pairRegular (q^2) B p x*(ψ x:ℂ)‖ ≤
      exp (x/2)*(regularValue (q^2) B 0 x).re*ψ x := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx0 := hB.trans hx.le
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hψ x hx0)]
    apply mul_le_mul_of_nonneg_right _ (hψ x hx0)
    simpa only [one_div,inv_mul_eq_div] using pairRegular_modulus_le (by linarith : 0<q) hp hp0 hp B hx0
  have hI := hi.mono' hcont.aestronglyMeasurable hb
  exact ⟨hI,(integral_mono_ae hI.norm hi hb).trans hc⟩

end ABCFormal.PoschlSeries
