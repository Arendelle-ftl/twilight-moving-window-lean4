import ABCFormal.PoschlCapInterior
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Two constant-potential comparison intervals control the overlap with the
exponentially decaying tail of the capped bound state beyond the crest. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace ABCFormal.PoschlSeries

theorem positive_ode_growth {V u v : ℝ → ℝ} (hs : ABCFormal.DirichletZeroSolution V u v)
    (hV : ∀ x, 0 ≤ x → 0 ≤ V x) {k a b : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b)
    (hcap : ∀ x ∈ Icc a b, V x ≤ k^2) :
    u b+v b/k ≤ (u a+v a/k)*exp (k*(b-a)) := by
  let e := fun x => exp (-(k*(x-a)))
  have de x : HasDerivAt e (-k*e x) x := by
    simpa only [e, Pi.neg_apply, id_eq, mul_one, mul_comm] using! ((((hasDerivAt_id x).sub_const a).const_mul k).neg.exp)
  have hu x (hx : 0 ≤ x) := hx.trans (hs.lower_bounds hV x hx).1
  have hsub : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  have hc : ContinuousOn (fun x => -((u x+v x/k)*e x)) (Icc a b) :=
    (((hs.u_cont.mono hsub).add
      ((hs.v_cont.mono hsub).div_const k)).mul
        (fun x _ => (de x).continuousAt.continuousWithinAt)).neg
  have hd (x : ℝ) (hx : x ∈ Ico a b) : HasDerivWithinAt
      (fun x => -((u x+v x/k)*e x)) ((k^2-V x)*u x*e x/k) (Ici x) x := by
    have hx0 := ha.trans hx.1
    refine ((((hs.u_right x hx0).add ((hs.v_right x hx0).div_const k)).mul
      (de x).hasDerivWithinAt).neg).congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp [hk.ne']; ring
  have h := image_le_of_deriv_right_le_deriv_boundary (f:=fun _ => -((u a+v a/k)*e a))
    (f':=fun _=>0) (a:=a) (b:=b) continuousOn_const (fun _ _ => hasDerivWithinAt_const ..)
    le_rfl hc hd (fun x hx => div_nonneg (mul_nonneg (mul_nonneg
      (sub_nonneg.mpr (hcap x ⟨hx.1,hx.2.le⟩)) (hu x (ha.trans hx.1))) (exp_pos _).le) hk.le)
    (right_mem_Icc.mpr hab)
  have h1 := neg_le_neg_iff.mp h
  have he : e a = 1 := by simp [e]
  rw [he,mul_one] at h1
  have hh := mul_le_mul_of_nonneg_right h1 (exp_pos (k*(b-a))).le
  dsimp only [e] at hh
  rwa [mul_assoc,← exp_add,neg_add_cancel, exp_zero,mul_one] at hh

private theorem cap_beyond_two {q B x : ℝ} (h : B+2 ≤ x) :
    q^2/cosh (x-B)^2 ≤ (q/2)^2 := by
  have h2 : 2 ≤ cosh (2:ℝ) := by
    have h1 : 2 ≤ exp (1:ℝ) := by linarith [add_one_le_exp (1:ℝ)]
    have h2 : 4 ≤ exp (2:ℝ) := by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [mul_self_le_mul_self (by norm_num : 0≤(2:ℝ)) h1]
    rw [cosh_eq]; linarith [exp_pos (-(2:ℝ))]
  have hc : 2 ≤ cosh (x-B) := h2.trans (cosh_le_cosh.mpr
    (by rw [abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (by linarith : 0≤x-B)]; linarith))
  rw [div_pow]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
  exact pow_le_pow_left₀ (by norm_num) hc 2

/-- Integrating factors before and after distance two give a single
integrable majorant, uniform over all sufficiently high barriers. -/
theorem cap_exterior_data_bound {u v : ℝ → ℝ} {q m B : ℝ}
    (hs : ABCFormal.DirichletZeroSolution (fun x => q^2/cosh (x-B)^2) u v)
    (hq : 4 ≤ q) (hm : q-1 ≤ m) (hB : 0 ≤ B) {x : ℝ} (hx : B ≤ x) :
    u x * exp (-m*(x-B)) ≤ 2*exp 4*(u B+v B/q)*exp (-(x-B)) := by
  have hV (x : ℝ) (_ : 0 ≤ x) : 0 ≤ q^2/cosh (x-B)^2 := by positivity
  have hu x (hx : 0 ≤ x) := hx.trans (hs.lower_bounds hV x hx).1
  have hv x (hx : 0 ≤ x) := zero_le_one.trans (hs.lower_bounds hV x hx).2
  have hq0 : 0 < q := by linarith
  let Y := u B+v B/q
  have hY : 0 ≤ Y := add_nonneg (hu B hB) (div_nonneg (hv B hB) hq0.le)
  have hbase x (hx : B ≤ x) := positive_ode_growth hs hV hq0 hB hx
    (fun t _ => div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_cosh (t-B))))
  have h3 : 0 ≤ B+2 := by linarith
  have hsum : u (B+2)+v (B+2)/(q/2) ≤ 2*Y*exp (2*q) := by
    have hh := hbase (B+2) (by linarith)
    rw [show q*(B+2-B)=2*q by ring] at hh
    change u (B+2)+v (B+2)/q ≤ Y*exp (2*q) at hh
    rw [show v (B+2)/(q/2)=2*(v (B+2)/q) by ring]
    nlinarith [hu (B+2) h3]
  change _ ≤ 2*exp 4*Y*exp (-(x-B))
  have hx0 := hB.trans hx
  by_cases hnear : x ≤ B+2
  · have hg := (le_add_of_nonneg_right (div_nonneg (hv x hx0) hq0.le)).trans (hbase x hx)
    calc
      _ ≤ Y*exp (q*(x-B))*exp (-m*(x-B)) := mul_le_mul_of_nonneg_right hg (exp_pos _).le
      _ = Y*exp ((q-m+1)*(x-B))*exp (-(x-B)) := by
        rw [mul_assoc, ← exp_add,mul_assoc,← exp_add]; congr 2; ring
      _ ≤ 2*exp 4*Y*exp (-(x-B)) := by
        have he : exp ((q-m+1)*(x-B)) ≤ exp 4 := exp_le_exp.mpr
          (by nlinarith [mul_nonneg (show 0≤m-q+1 by linarith) (sub_nonneg.mpr hx)])
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        nlinarith [mul_le_mul_of_nonneg_left he hY,mul_nonneg hY (exp_pos 4).le]
  · have hfar : B+2 ≤ x := (le_of_not_ge hnear)
    have hf := positive_ode_growth hs hV (half_pos hq0) h3 hfar
      (fun t ht => cap_beyond_two ht.1)
    have hraw := (le_add_of_nonneg_right (div_nonneg (hv x hx0) (half_pos hq0).le)).trans
      (hf.trans (mul_le_mul_of_nonneg_right hsum (exp_pos _).le))
    calc
      _ ≤ 2*Y*exp (2*q)*exp ((q/2)*(x-(B+2)))*exp (-m*(x-B)) :=
        mul_le_mul_of_nonneg_right hraw (exp_pos _).le
      _ = 2*Y*exp ((q-m+1)*2+(q/2-m+1)*(x-(B+2)))*exp (-(x-B)) := by
        simp only [mul_assoc,← Real.exp_add]; congr 2; ring_nf
      _ ≤ 2*exp 4*Y*exp (-(x-B)) := by
        have hn := mul_nonpos_of_nonpos_of_nonneg (show q/2-m+1≤0 by linarith) (sub_nonneg.mpr hfar)
        have he : exp ((q-m+1)*2+(q/2-m+1)*(x-(B+2))) ≤ exp 4 := exp_le_exp.mpr (by linarith)
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (show 0≤2*Y by positivity)) (exp_pos (-(x-B))).le
        linarith

theorem cap_exterior_pointwise {u v : ℝ → ℝ} {q m B : ℝ}
    (hs : ABCFormal.DirichletZeroSolution (fun x => q^2/cosh (x-B)^2) u v)
    (hq : 4 ≤ q) (hm : q-1 ≤ m) (hB : 0 ≤ B) {x : ℝ} (hx : B ≤ x) :
    u x * exp (-m*(x-B)) ≤ 2*exp 4*(v B+m*u B)*exp (-(x-B)) := by
  have hV (x : ℝ) (_ : 0 ≤ x) : 0 ≤ q^2/cosh (x-B)^2 := by positivity
  have hu := hB.trans (hs.lower_bounds hV B hB).1
  have hv := zero_le_one.trans (hs.lower_bounds hV B hB).2
  have hY : u B+v B/q ≤ v B+m*u B := by
    have hdiv : v B/q ≤ v B := div_le_self hv (by linarith)
    nlinarith [mul_nonneg (show 0≤m-1 by linarith) hu]
  exact (cap_exterior_data_bound hs hq hm hB hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by positivity)) (exp_pos _).le)

theorem cap_exterior_overlap {u v ψ : ℝ → ℝ} {q m B : ℝ}
    (hs : ABCFormal.DirichletZeroSolution (fun x => q^2/cosh (x-B)^2) u v)
    (hq : 4 ≤ q) (hm : q-1 ≤ m) (hB : 0 ≤ B) (hp : 0 ≤ ψ B)
    (hψc : Continuous ψ) (htail : ∀ x, B ≤ x → ψ x = ψ B * exp (-m*(x-B))) :
    IntegrableOn (fun x => u x*ψ x) (Ioi B) ∧
      (∫ x in Ioi B, u x*ψ x) ≤ 2*exp 4*((v B+m*u B)*ψ B) := by
  let C := 2*exp 4*((v B+m*u B)*ψ B)
  have hV (x : ℝ) (_ : 0 ≤ x) : 0 ≤ q^2/cosh (x-B)^2 := by positivity
  have hu x (hx : 0 ≤ x) := hx.trans (hs.lower_bounds hV x hx).1
  have major (x : ℝ) (hx : B ≤ x) : u x*ψ x ≤ C*exp B*exp (-x) := by
    have h := mul_le_mul_of_nonneg_right (cap_exterior_pointwise hs hq hm hB hx) hp
    dsimp [C]
    rw [htail x hx,mul_assoc _ (exp B),←exp_add,show B+ -x= -(x-B) by ring]
    nlinarith only [h]
  have hi := (integrableOn_exp_neg_Ioi B).const_mul (C*exp B)
  have hfC := (hs.u_cont.mono (show Ioi B ⊆ Ici 0 by intro x hx; exact hB.trans hx.le)).mul hψc.continuousOn
  have hi' : IntegrableOn (fun x => u x*ψ x) (Ioi B) := by
    apply hi.mono' (hfC.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hp' : 0 ≤ ψ x := (htail x hx.le) ▸ mul_nonneg hp (exp_pos _).le
    rw [Pi.mul_apply, Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hu x (hB.trans hx.le)) hp')]
    exact major x hx.le
  refine ⟨hi',?_⟩
  apply (integral_mono_ae hi' hi (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact major x hx.le)).trans_eq
  rw [integral_const_mul,integral_exp_neg_Ioi, mul_assoc, ←exp_add,add_neg_cancel,exp_zero,mul_one]

end ABCFormal.PoschlSeries
