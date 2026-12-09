import ABCFormal.PoschlMassGeometry
import ABCFormal.ForbiddenGrowth

/-! Sharp lower action of the mass: integrate an explicit forbidden-region
growth estimate on a unit interval in the interior flank of the barrier. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter MeasureTheory
open scoped Topology

private theorem radial_sign {f v : ℂ} (h : 0<(v/f).re) :
    0<‖f‖ ∧ 0≤(star f*v).re := by
  have hn : f≠0 := by rintro rfl; simp at h
  refine ⟨norm_pos_iff.mpr hn, ?_⟩
  rw [Complex.div_re, ← add_div] at h
  have h' := (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hn)).mp h
  simp only [Complex.mul_re, Complex.star_def,Complex.conj_re, Complex.conj_im,neg_mul, sub_neg_eq_add]
  linarith only [h']

private theorem window_mass_lower {q c R D : ℝ} {p : ℂ} (hp : ‖p‖≤1/2)
    (hB : R+2≤Real.log (c*q)) (hR : 0≤R) (hq : 1≤q) (hD : 0≤D)
    (h : ∀ u ∈ Icc (R+1) (R+2), D≤‖inwardWave q (Real.log (c*q)) p u‖) :
    D^2 ≤ rawMass q c p := by
  let B := Real.log (c*q)
  let v := fun x : ℝ => Complex.normSq (rightJost (q^2) B p x)
  let a := B-(R+2)
  let b := B-(R+1)
  have ha : 0≤a := sub_nonneg.mpr hB
  have hab : a≤b := by dsimp [a,b]; linarith
  have hb : b≤outerRadius q B := by dsimp [b,outerRadius]; linarith [Real.log_nonneg hq]
  have hv : Continuous v := Complex.continuous_normSq.comp (continuous_iff_continuousAt.mpr
    (fun x => (rightJost_hasDerivAt (sq_nonneg q) hp B x).continuousAt))
  calc
    _ = ∫ x : ℝ in a..b, D^2 := by simp [a,b]; ring
    _ ≤ ∫ x : ℝ in a..b, v x := by
      apply intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable ..) (hv.intervalIntegrable ..)
      intro x hx
      have hx' : B-x ∈ Icc (R+1) (R+2) := by
        have h1 : B-(R+2)≤x := hx.1
        have h2 : x≤B-(R+1) := hx.2
        constructor <;> linarith
      have hr := h (B-x) hx'
      change D ≤ ‖rightJost (q^2) B p (B-(B-x))‖ at hr
      rw [sub_sub_cancel] at hr
      change D^2 ≤ Complex.normSq _
      rw [← Complex.sq_norm]
      exact pow_le_pow_left₀ hD hr 2
    _ ≤ _ := intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall (fun _ => Complex.normSq_nonneg _)) (hv.intervalIntegrable ..)

theorem eventually_rawMass_lower {p : ℝ→ℂ} {c ε R : ℝ}
    (hc : 0<c) (hε : 0<ε) (hε' : ε<1) (hR : 0≤R) (hp : ∀ᶠ q in atTop, ‖p q‖≤1/2)
    (hlaunch : ∀ᶠ q : ℝ in atTop,
      let x := Real.log (c*q)+Real.log (q/Real.sqrt (1/8))
      0 < (-(rightJostSlope (q^2) (Real.log (c*q)) (p q) x) /
        rightJost (q^2) (Real.log (c*q)) (p q) x).re) :
    ∀ᶠ q : ℝ in atTop,
      let x := Real.log (c*q)+Real.log (q/Real.sqrt (1/8))
      ((1-ε)/(2*Real.cosh R))^2 * ‖rightJost (q^2) (Real.log (c*q)) (p q) x‖^2 *
        Real.exp (2*(1-ε)*q*(2*Real.arctan (Real.sinh R))-4*R) ≤ rawMass q c (p q) := by
  have hB := Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  filter_upwards [hp,hlaunch,eventually_forbidden_geometry hp hR hε hε',eventually_ge_atTop (1:ℝ),
    hB.eventually_ge_atTop (R+2)] with q hpq hlaunch' HG hq hB
  let B := Real.log (c*q)
  let l := inwardLaunch q
  let f := inwardWave q B (p q)
  let v := inwardSlope q B (p q)
  have hlift : B-l = B+Real.log (q/Real.sqrt (1/8)) := by simp [l,inwardLaunch,launchScale]
  have hj : 0<(v l/f l).re := by simpa only [v,f,inwardWave,inwardSlope,hlift,B] using hlaunch'
  obtain ⟨hn,hj'⟩ := radial_sign hj
  obtain ⟨hl,hpath,hdeep⟩ := HG
  let D := (1-ε)/(2*Real.cosh R)
  let T := (1-ε)*q*(2*Real.arctan (Real.sinh R))-2*R
  have hD : 0≤D := div_nonneg (sub_nonneg.mpr hε'.le) (by positivity)
  have hqo : subMomentum ε q R≤q := by
    apply (div_le_iff₀ (Real.cosh_pos R)).mpr
    have hx := mul_le_mul_of_nonneg_left (Real.one_le_cosh R) (by linarith : 0≤q)
    nlinarith only [hx,mul_nonneg hε.le (by linarith : 0≤q)]
  have hratio : D ≤ subMomentum ε q (-R)/(q+1) := by
    unfold D subMomentum
    rw [Real.cosh_neg,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hε'.le)
      (mul_nonneg (sub_nonneg.mpr hq) (Real.cosh_pos R).le)]
  have hW := window_mass_lower (c:=c) hpq hB hR hq (mul_nonneg (mul_nonneg hD hn.le) (Real.exp_pos T).le)
  have hbound : (D*‖f l‖*Real.exp T)^2 ≤ rawMass q c (p q) := by
    apply hW
    intro r hr
    have H := ABCFormal.Forbidden.forbidden_amplification (Q:=q) (l:=l) (a:= -R) (b:=R) (r:=r)
      hl (by linarith) hr.1 (inwardWave_deriv hpq) (inwardSlope_deriv hpq) hn hj'
      (fun x hx => hpath x ⟨hx.1, hx.2.trans hr.2⟩) hdeep
      (fun x _ => subMomentum_slope hε' (by linarith) x)
      (fun x _ => subMomentum_deriv ε q x) (fun x _ => subPrimitive_deriv ε q x)
      (by linarith) hqo
    have ht : subPrimitive ε q R-subPrimitive ε q (-R)-(R-(-R))=T := by
      simp [subPrimitive,T,Real.sinh_neg,Real.arctan_neg]; ring
    rw [ht] at H
    refine le_trans ?_ H
    have hM := mul_le_mul_of_nonneg_right hratio (mul_nonneg hn.le (Real.exp_pos T).le)
    convert hM using 1 <;> ring
  have htwo : Real.exp T ^ 2=Real.exp (2*(1-ε)*q*(2*Real.arctan (Real.sinh R))-4*R) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [T]
    ring
  simpa only [mul_pow,htwo,f,inwardWave,hlift,B,D] using hbound

end ABCFormal.PoschlSeries
