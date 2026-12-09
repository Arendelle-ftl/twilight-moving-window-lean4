import ABCFormal.PoschlCapOverlap

/-! A q-uniform exponential majorant for the positive capped preparation
paired with the open zero-energy solution on the forbidden inner flank. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Real MeasureTheory
open scoped Topology

private theorem grow_between {a b : ℝ} (hab : a≤b) {f df : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x∈Ico a b, HasDerivWithinAt f (df x) (Ici x) x)
    (hpos : ∀ x∈Ico a b, 0≤df x) : f a≤f b :=
  image_le_of_deriv_right_le_deriv_boundary (f:=fun _ => f a) (f':=fun _ => 0)
    (a:=a) (b:=b) continuousOn_const (fun _ _ => hasDerivWithinAt_const ..) le_rfl hc hd hpos
    (right_mem_Icc.mpr hab)

/-- If V≥1/h² over the preceding interval of length h, then u≤2h u′.
The proof integrates two monotonicity inequalities; no smooth WKB expansion
is required. -/
theorem near_flank_slope {V u v : ℝ → ℝ} (hs : ABCFormal.DirichletZeroSolution V u v)
    (hV : ∀ x, 0≤x → 0≤V x) {x h : ℝ} (hh : 0<h) (hx : h≤x)
    (hhigh : ∀ t ∈ Icc (x-h) x, 1/h^2 ≤ V t) : u x ≤ 2*h*v x := by
  have mU {a b : ℝ} (ha : 0≤a) (hab : a≤b) : u a≤u b :=
    grow_between hab (hs.u_cont.mono (fun _ h => ha.trans h.1)) (fun t ht => hs.u_right t (ha.trans ht.1))
      (fun t ht => zero_le_one.trans (hs.lower_bounds hV t (ha.trans ht.1)).2)
  have mV {a b : ℝ} (ha : 0≤a) (hab : a≤b) : v a≤v b := by
    apply grow_between hab (hs.v_cont.mono (fun _ h => ha.trans h.1))
      (fun t ht => hs.v_right t (ha.trans ht.1))
    intro t ht
    exact mul_nonneg (hV t (ha.trans ht.1)) ((ha.trans ht.1).trans (hs.lower_bounds hV t (ha.trans ht.1)).1)
  let a := x-h
  have ha : 0≤a := sub_nonneg.mpr hx
  have hax : a≤x := sub_le_self x hh.le
  have hUv : u x-u a ≤h*v x := by
    have H := grow_between (f:=fun t => v x*t-u t) (df:=fun t => v x-v t) hax
      ((continuousOn_const.mul continuousOn_id).sub (hs.u_cont.mono (fun _ ht => ha.trans ht.1)))
      (fun t ht => (((hasDerivAt_id t).const_mul (v x)).hasDerivWithinAt.sub
        (hs.u_right t (ha.trans ht.1))).congr_deriv (by ring))
      (fun t ht => sub_nonneg.mpr (mV (ha.trans ht.1) ht.2.le))
    dsimp [a] at H ⊢
    linarith
  let K := 1/h^2*u a
  have hk (t : ℝ) (ht : t∈Icc a x) : K≤V t*u t := mul_le_mul (hhigh t ht)
    (mU ha ht.1) (ha.trans (hs.lower_bounds hV a ha).1) (hV t (ha.trans ht.1))
  have H := grow_between (f:=fun t => v t-K*t) (df:=fun t => V t*u t-K) hax
    ((hs.v_cont.mono (fun t (ht : t ∈ Icc a x) => ha.trans ht.1)).sub (continuousOn_const.mul continuousOn_id))
    (fun t ht => ((hs.v_right t (ha.trans ht.1)).sub (((hasDerivAt_id t).const_mul K).hasDerivWithinAt)).congr_deriv (by ring))
    (fun t ht => sub_nonneg.mpr (hk t ⟨ht.1,ht.2.le⟩))
  have hv0 := zero_le_one.trans (hs.lower_bounds hV a ha).2
  have H' : K*h ≤v x := by dsimp only [a] at H; linarith
  have hK : K*h = u a/h := by dsimp only [K]; field_simp
  rw [hK,div_le_iff₀ hh] at H'
  linarith

theorem cap_flank_ratio {q c x : ℝ} (hc : 0<c) (hq : 0<q)
    (hx : 1≤x) (hxB : x≤log (c*q)) (hfar : c*exp 1*exp (-x)≤1)
    {u v : ℝ → ℝ} (hs : ABCFormal.DirichletZeroSolution
      (fun t => q^2/(cosh (t-log (c*q)))^2) u v) :
    u x ≤ 2*(c*exp 1)*exp (-x)*v x := by
  let h := c*exp 1*exp (-x)
  have hp : 0<h := by dsimp [h]; positivity
  have H := near_flank_slope hs (fun t _ => by positivity) hp (le_trans hfar hx)
  have hK : 1/h^2=(exp (x-1)/c)^2 := by
    dsimp [h]
    rw [Real.exp_sub,Real.exp_neg]
    field_simp
  have he := H (fun t ht => by
    rw [hK]
    have eq := PoschlTeller.capped_tail_floor hc hq (R:=x-1) (x:=t) (by linarith) (by dsimp only [h] at ht; linarith [ht.1])
    rw [PoschlTeller.cappedPotential, min_eq_left (ht.2.trans hxB),PoschlTeller.potential,div_pow] at eq
    simpa only [div_pow] using eq)
  convert he using 1; dsimp [h]; ring

/-- From uψ≤C exp(−x) W and W′=energyuψ one gets a sharp uniform W and
a pointwise integrable weighted majorant on any [L,B], independent of B. -/
theorem cap_wronskian_flank_bound {F W : ℝ → ℝ} {L B energy C : ℝ}
    (henergy : 0≤energy) (hC : 0≤C)
    (hW : ContinuousOn W (Icc L B))
    (hD : ∀ x∈Icc L B, HasDerivWithinAt W (energy*F x) (Ici x) x)
    (hF : ∀ x∈Icc L B, F x≤C*exp (-x)*W x)
    (hWL : 0≤W L) :
    ∀ x∈Icc L B, W x≤W L*exp (energy*C*exp (-L)) ∧
      F x≤C*(W L*exp (energy*C*exp (-L)))*exp (-x) := by
  intro x hx
  let J := fun t => Real.exp (energy*C*Real.exp (-t))
  have hJ (t : ℝ) : HasDerivAt J (-(energy*C*exp (-t))*J t) t := by
    exact ((((hasDerivAt_id t).neg.exp).const_mul (energy*C)).exp).congr_deriv (by dsimp [J]; ring)
  have hsub : Icc L x ⊆ Icc L B := fun t ht => ⟨ht.1,ht.2.trans hx.2⟩
  have H := grow_between (f:=fun t => -(W t*J t))
    (df:=fun t => -(energy*F t*J t + W t*(-(energy*C*exp (-t))*J t))) hx.1
    (((hW.mono hsub).mul (fun t _ => (hJ t).continuousAt.continuousWithinAt)).neg)
    (fun t ht => ((hD t (hsub ⟨ht.1,ht.2.le⟩)).mul (hJ t).hasDerivWithinAt).neg)
    (fun t ht => by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF t (hsub ⟨ht.1,ht.2.le⟩)) henergy)
        (show 0≤J t from (exp_pos _).le)
      nlinarith only [h])
  have H' := neg_le_neg_iff.mp H
  have e : 1≤J x := Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg henergy hC) (exp_pos _).le)
  have hb : W x≤W L*J L := by
    by_cases hw : 0≤W x
    · exact (le_mul_of_one_le_right hw e).trans H'
    · exact (le_of_not_ge hw).trans (mul_nonneg hWL (exp_pos _).le)
  refine ⟨hb, (hF x hx).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hb (mul_nonneg hC (exp_pos _).le)).trans_eq (by ring)
end ABCFormal.PoschlSeries
