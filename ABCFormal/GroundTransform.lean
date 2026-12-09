import ABCFormal.PoschlCappedExistence
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Positivity and the ground-state transform for the physical crest-capped
preparation. The quadratic-form bound is tested on the interior Dirichlet
form core. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval
namespace ABCFormal

private theorem wr_const_nonneg {f df g dg A : ℝ→ℝ} {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hf : ∀ t, 0≤t → HasDerivAt f (df t) t ∧ HasDerivAt df (A t*f t) t)
    (hg : ∀ t, 0≤t → HasDerivAt g (dg t) t ∧ HasDerivAt dg (A t*g t) t) :
    f y*dg y-df y*g y = f x*dg x-df x*g x := by
  let W := fun t => f t*dg t-df t*g t
  have hd (t : ℝ) (ht : t∈uIcc x y) : HasDerivAt W 0 t := by
    have h := (le_min hx hy).trans ht.1
    apply (((hf t h).1.mul (hg t h).2).sub ((hf t h).2.mul (hg t h).1)).congr_deriv
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const (μ:=volume))
  exact sub_eq_zero.mp (by simpa using H.symm)

/-- A nonnegative, normalized solution cannot have an interior zero:
its derivative would vanish at a local minimum, forcing both of its
Wronskians with the two fundamental solutions to vanish identically. -/
theorem PoschlSeries.CappedPreparation.strictPositive {q B eig E : ℝ} {u v : ℝ→ℝ}
    (h : PoschlSeries.CappedPreparation q B eig E u v) {x : ℝ} (hx : 0<x) : 0<u x := by
  apply lt_of_le_of_ne (h.nonneg x hx.le)
  intro hux
  have hmin : IsLocalMin u x := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hux ▸ h.nonneg y (le_of_lt hy)
  have hv := hmin.hasDerivAt_eq_zero (h.deriv x hx.le)
  let V := PoschlTeller.cappedPotential q B
  let T := Compact.canonicalTransfer (PoschlTeller.cappedPotential_continuous q B)
  have H (y : ℝ) (hy : 0≤y) : u y=0 := by
    have hc (t : ℝ) (_ : 0≤t) : HasDerivAt (fun s => (T.c eig s).re) (T.dc eig t).re t ∧
        HasDerivAt (fun s => (T.dc eig s).re) ((V t-eig)*(T.c eig t).re) t := by
      refine ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (T.ode eig t).2.2.1,?_⟩
      simpa only [V, Function.comp_def, ← Complex.ofReal_sub,Complex.reCLM_apply,Complex.re_ofReal_mul] using!
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (T.ode eig t).2.2.2
    have hd (t : ℝ) (ht : 0≤t) : HasDerivAt u (v t) t ∧ HasDerivAt v ((V t-eig)*u t) t :=
      ⟨h.deriv t ht,h.equation t ht⟩
    have h1 := wr_const_nonneg hx.le hy (A:=fun t => V t-eig) hd (fun t _ => T.shoot_ode eig t)
    have h2 := wr_const_nonneg hx.le hy (A:=fun t => V t-eig) hd hc
    simp only [←hux,hv,zero_mul,sub_self] at h1 h2
    have hw := T.shoot_wronskian eig y
    linear_combination (T.c eig y).re*h1-T.shoot eig y*h2-u y*hw
  have HH : (∫ t in Ioi (0:ℝ),u t^2)=0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [H t (le_of_lt ht)]
  linarith [h.normalized]

/-- Picone's identity for a positive solution. Its square integrand is
u²((f/u)')², written without an extra outer division. -/
theorem ground_transform {V u v f df : ℝ→ℝ} {E a b : ℝ} (hab : a≤b)
    (hu : ∀ x∈Icc a b, HasDerivAt u (v x) x)
    (hv : ∀ x∈Icc a b, HasDerivAt v ((V x-E)*u x) x)
    (hp : ∀ x∈Icc a b, 0<u x)
    (hf : ∀ x∈Icc a b, HasDerivAt f (df x) x)
    (hc : ContinuousOn V (Icc a b)) (hdf : ContinuousOn df (Icc a b))
    (ha : f a=0) (hb : f b=0) :
    (∫ x in a..b, df x^2+(V x-E)*f x^2) = ∫ x in a..b, (df x-v x/u x*f x)^2 := by
  let P := fun x => (v x/u x)*f x^2
  let Q := fun x => df x^2+(V x-E)*f x^2
  let S := fun x => (df x-v x/u x*f x)^2
  have HD (x : ℝ) (hx : x∈uIcc a b) : HasDerivAt P (Q x-S x) x := by
    rw [uIcc_of_le hab] at hx
    apply (((hv x hx).div (hu x hx) (hp x hx).ne').mul ((hf x hx).pow 2)).congr_deriv
    simp only [Q,S,Pi.div_apply,Pi.pow_apply]
    field_simp [(hp x hx).ne']; ring
  have cu : ContinuousOn u (Icc a b) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc a b) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have cQ : ContinuousOn Q (Icc a b) := (hdf.pow 2).add ((hc.sub continuousOn_const).mul (cf.pow 2))
  have cS : ContinuousOn S (Icc a b) := (hdf.sub ((cv.div cu (fun x hx => (hp x hx).ne')).mul cf)).pow 2
  have iQ := cQ.intervalIntegrable_of_Icc (μ:=volume) hab
  have iS := cS.intervalIntegrable_of_Icc (μ:=volume) hab
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt HD (iQ.sub iS)
  rw [intervalIntegral.integral_sub iQ iS] at H
  simpa [P,ha,hb,sub_eq_zero] using H

theorem PoschlSeries.CappedPreparation.rayleigh_interior {q B eig E : ℝ} {u v : ℝ→ℝ}
    (h : PoschlSeries.CappedPreparation q B eig E u v) {a b : ℝ} (ha : 0<a) (hab : a≤b)
    {f df : ℝ→ℝ} (hf : ∀ x∈Icc a b, HasDerivAt f (df x) x)
    (hd : ContinuousOn df (Icc a b)) (hfa : f a=0) (hfb : f b=0) :
    eig*(∫ x in a..b, f x^2) ≤ ∫ x in a..b, df x^2+PoschlTeller.cappedPotential q B x*f x^2 := by
  let V := PoschlTeller.cappedPotential q B
  have hV := PoschlTeller.cappedPotential_continuous q B
  have cf : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have G := ground_transform (V:=V) hab (fun x hx => h.deriv x (ha.le.trans hx.1))
    (fun x hx => h.equation x (ha.le.trans hx.1)) (fun _ hx => h.strictPositive (ha.trans_le hx.1))
    hf hV.continuousOn hd hfa hfb
  have hsign : 0 ≤ ∫ x in a..b, df x^2+(V x-eig)*f x^2 := G ▸ intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have eq (x : ℝ) : df x^2+(V x-eig)*f x^2=(df x^2+V x*f x^2)-eig*f x^2 := by ring
  simp only [eq] at hsign
  have iq : IntervalIntegrable (fun x => df x^2+V x*f x^2) volume a b :=
    ((hd.pow 2).add (hV.continuousOn.mul (cf.pow 2))).intervalIntegrable_of_Icc hab
  have im : IntervalIntegrable (fun x => eig*f x^2) volume a b :=
    (continuousOn_const.mul (cf.pow 2)).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_sub iq im,intervalIntegral.integral_const_mul] at hsign
  exact sub_nonneg.mp hsign

private theorem compact_interior_interval {K : Set ℝ} (hc : IsCompact K) (hK : K⊆Ioi 0) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧ K⊆Ioo a b := by
  rcases K.eq_empty_or_nonempty with hz|hn
  · exact ⟨1,2,by norm_num,by norm_num,by simp [hz]⟩
  obtain ⟨l,hl,hmin⟩ := hc.exists_isMinOn hn (continuousOn_id (s:=K))
  obtain ⟨r,hr,hmax⟩ := hc.exists_isMaxOn hn (continuousOn_id (s:=K))
  have hpos : 0<l := hK hl
  have hlr : l≤r := hmin hr
  refine ⟨l/2,r+1,half_pos hpos,by linarith,?_⟩
  intro x hx
  have h1 : l≤x := hmin hx
  have h2 : x≤r := hmax hx
  exact ⟨by linarith,by linarith⟩

/-- The normalized capped eigenvalue bounds the full half-line Rayleigh form
for every real compactly supported C¹ test function supported inside the
open half-line. Together with its exact normalized form expectation this
certifies its ground-state variational property on the Dirichlet form core. -/
theorem PoschlSeries.CappedPreparation.rayleigh_core {q B eig E : ℝ} {u v : ℝ→ℝ}
    (h : PoschlSeries.CappedPreparation q B eig E u v) {f : ℝ→ℝ}
    (hC : ContDiff ℝ 1 f) (hf : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    eig*(∫ x in Ioi (0:ℝ), f x^2) ≤
      ∫ x in Ioi (0:ℝ), (deriv f x)^2+PoschlTeller.cappedPotential q B x*f x^2 := by
  obtain ⟨a,b,ha,hab,hin⟩ := compact_interior_interval hf hs
  have hfsub := Set.Subset.trans (subset_tsupport f) hin
  have his : Ioo a b ⊆ Ioc a b := Ioo_subset_Ioc_self
  let Q := fun x => (deriv f x)^2+PoschlTeller.cappedPotential q B x*f x^2
  have hzero {x : ℝ} (hx : x∉Ioo a b) : f x=0 ∧ deriv f x=0 :=
    ⟨Function.notMem_support.mp (mt (fun h => hfsub h) hx),
      Function.notMem_support.mp (mt (fun h => hin (support_deriv_subset h)) hx)⟩
  have hm : Function.support (fun x => f x^2) ⊆ Ioc a b := by
    intro x hx; apply his
    by_contra H
    exact hx (by simp [(hzero H).1])
  have hQ : Function.support Q ⊆ Ioc a b := by
    intro x hx; apply his
    by_contra H
    exact hx (by simp [Q,(hzero H).1,(hzero H).2])
  have H := h.rayleigh_interior ha hab.le (fun x _ => (hC.differentiable (by norm_num) x).hasDerivAt)
    (hC.continuous_deriv (by norm_num)).continuousOn (hzero (by simp)).1 (hzero (by simp)).1
  have transfer (φ : ℝ→ℝ) (hφ : Function.support φ ⊆ Ioc a b) :
      (∫ x in a..b,φ x) = ∫ x in Ioi (0:ℝ),φ x := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset hφ]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun x hx => Function.notMem_support.mp (mt (fun hy => ha.trans (hφ hy).1) hx)
  exact (transfer _ hm ▸ transfer Q hQ ▸ H)

end ABCFormal
