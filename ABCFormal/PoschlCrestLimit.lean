import ABCFormal.PoschlSelection

/-! Reconstruction of the finite-height matching coefficient from the two
positive-weight averages of the crest profile and its first moment. -/
noncomputable section
open Filter Complex
open scoped Topology
namespace ABCFormal.PoschlSeries

def crestValueScaled (q : ℝ) (p : ℂ) : ℂ :=
  (q:ℂ)^(-(I*p))*profile (q^2) p (1/2)/(realProfile (q^2) (1/2):ℂ)

def crestMomentScaled (q : ℝ) (p : ℂ) : ℂ :=
  (q:ℂ)^(-(I*p))*moment 1 (q^2) p (1/2)/((q:ℂ)*(realProfile (q^2) (1/2):ℂ))

def crestSlopeScaled (q : ℝ) (p : ℂ) : ℂ := I*p/q*crestValueScaled q p-crestMomentScaled q p

theorem crest_norm_ne (q : ℝ) : (realProfile (q^2) (1/2):ℂ)≠0 := by
  apply Complex.ofReal_ne_zero.mpr
  have h := profile_zero_ge_one (sq_nonneg q) (w:=1/2) (by norm_num) (by norm_num)
  rw [profile_zero_eq,Complex.ofReal_re] at h
  linarith

theorem crest_unscale (q B : ℝ) (hq : 0<q) (p : ℂ) :
    let v := Complex.exp (I*p*((B:ℂ)+(Real.log q:ℂ))) * (realProfile (q^2) (1/2):ℂ)
    rightJost (q^2) B p B = v*crestValueScaled q p ∧
    rightJostSlope (q^2) B p B = (q:ℂ)*v*crestSlopeScaled q p := by
  let w := (1/2:ℂ)
  have hw : (wallArgument B B:ℂ)=w := by simp [wallArgument,w]; norm_num
  have he : Complex.exp (I*p*((B:ℂ)+(Real.log q:ℂ))) * (q:ℂ)^(-(I*p)) = Complex.exp (I*p*B) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),← Complex.ofReal_log hq.le,
      ← Complex.exp_add]; congr 1; ring
  have hq0 : (q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hbase := crest_norm_ne q
  have a (b v s N t : ℂ) (hN:N≠0) (hh:v*s=b) : b*t=v*N*(s*t/N) := by rw [← hh]; field_simp
  have d (b v s N q ip a m : ℂ) (hN:N≠0) (hQ:q≠0) (hh:v*s=b) :
      b*(ip*a-m)=q*(v*N)*(ip/q*(s*a/N)-s*m/(q*N)) := by rw [← hh]; field_simp
  constructor
  · simpa only [rightJost,hw,crestValueScaled] using a _ _ _ _ (profile (q^2) p w) hbase he
  · change Complex.exp (I*p*B)*(I*p*moment 0 (q^2) p (wallArgument B B)+
      2*((wallArgument B B:ℂ)-1)*moment 1 (q^2) p (wallArgument B B)) = _
    rw [hw,moment_zero,show 2*(w-1)=(-1:ℂ) by norm_num [w],neg_one_mul,← sub_eq_add_neg]
    exact d _ _ _ _ _ _ _ _ hbase hq0 he

theorem crestRatio_scaled {q c : ℝ} (hq : 0<q) (hc : 0<c) (p : ℂ)
    (ha : crestValueScaled q p≠0) (hd : crestSlopeScaled q p≠0) :
    crestRatio (q^2) (Real.log (c*q)) p = Complex.exp (2*I*p*(Real.log c:ℂ)) *
      (crestValueScaled q (-p)/crestValueScaled q p+crestSlopeScaled q (-p)/crestSlopeScaled q p)/2 := by
  let B := Real.log (c*q)
  let v := fun t : ℂ => Complex.exp (I*t*((B:ℂ)+(Real.log q:ℂ)))*(realProfile (q^2) (1/2):ℂ)
  have hplus := crest_unscale q B hq p
  have hminus := crest_unscale q B hq (-p)
  have hv (t : ℂ) : v t≠0 := mul_ne_zero (Complex.exp_ne_zero _) (crest_norm_ne q)
  have he : Complex.exp (4*I*p*B)*v (-p) = Complex.exp (2*I*p*(Real.log c:ℂ))*v p := by
    unfold v
    rw [←mul_assoc,←mul_assoc,←Complex.exp_add,←Complex.exp_add]
    congr 2
    dsimp [B]
    rw [Real.log_mul hc.ne' hq.ne']
    push_cast
    ring
  change crestRatio (q^2) B p = _
  unfold crestRatio crestConnection
  rw [hplus.1,hplus.2,hminus.1,hminus.2]
  have alg (u v a d A D H G Q : ℂ) (hu:u≠0) (ha:a≠0) (hd:d≠0) (hQ:Q≠0) (hh : H*v=G*u) :
      (u*a*(-(Q*v*D))-(Q*u*d)*(v*A))/(u*a*(-(Q*u*d))-(Q*u*d)*(u*a))*H = G*(A/a+D/d)/2 := by
    rw [show u*a*(-(Q*u*d))-(Q*u*d)*(u*a)= -2*Q*u^2*a*d by ring]
    rw [show G=H*v/u from (eq_div_iff hu).2 hh.symm]
    field_simp [hu,ha,hd,hQ]
    ring_nf
  exact alg _ _ _ _ _ _ _ _ _ (hv p) ha hd (Complex.ofReal_ne_zero.mpr hq.ne') he

/-- The exact Gamma multiplier left by the crest when both normalized complex
moments converge. The fast phases have canceled before taking limits. -/
theorem crestRatio_limit_of_moments {P : ℝ → ℂ} {p : ℂ} {c : ℝ} (hc : 0<c)
    (hP : Tendsto P atTop (𝓝 p)) (hp : |p.im|<1/2)
    (hV : Tendsto (fun q => crestValueScaled q (P q)) atTop (𝓝 (Gamma (1-I*p))))
    (hM : Tendsto (fun q => crestMomentScaled q (P q)) atTop (𝓝 (Gamma (1-I*p))))
    (hV' : Tendsto (fun q => crestValueScaled q (-(P q))) atTop (𝓝 (Gamma (1-I*(-p)))))
    (hM' : Tendsto (fun q => crestMomentScaled q (-(P q))) atTop (𝓝 (Gamma (1-I*(-p))))) :
    Tendsto (fun q => crestRatio (q^2) (Real.log (c*q)) (P q)) atTop
      (𝓝 (Complex.exp (2*I*p*(Real.log c:ℂ))*(Gamma (1-I*(-p))/Gamma (1-I*p)))) := by
  have hi : Tendsto (fun q:ℝ => ((q:ℂ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have slope {P : ℝ → ℂ} {p G : ℂ} (hP : Tendsto P atTop (𝓝 p))
      (hV : Tendsto (fun q => crestValueScaled q (P q)) atTop (𝓝 G))
      (hM : Tendsto (fun q => crestMomentScaled q (P q)) atTop (𝓝 G)) :
      Tendsto (fun q => crestSlopeScaled q (P q)) atTop (𝓝 (-G)) := by
    simpa [crestSlopeScaled,div_eq_mul_inv] using ((((hP.const_mul I).mul hi).mul hV).sub hM)
  have hd := slope hP hV hM
  have hdn := slope hP.neg hV' hM'
  have hn : Gamma (1-I*p) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [Complex.mul_re]; linarith [(abs_lt.mp hp).1])
  have h := (((Complex.continuous_exp.tendsto _).comp ((hP.const_mul (2*I)).mul_const (Real.log c:ℂ))).mul
    ((hV'.div hV hn).add (hdn.div hd (neg_ne_zero.mpr hn)))).div_const 2
  convert h.congr' (f₂:=fun q => crestRatio (q^2) (Real.log (c*q)) (P q)) ?_ using 1
  · congr 1
    simp only [neg_div_neg_eq]
    ring
  · filter_upwards [eventually_gt_atTop (0:ℝ),hV.eventually_ne hn,hd.eventually_ne (neg_ne_zero.mpr hn)] with q hq ha hd
    exact (crestRatio_scaled hq hc _ ha hd).symm

end ABCFormal.PoschlSeries
