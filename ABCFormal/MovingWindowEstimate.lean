import ABCFormal.MovingWindowScale
import ABCFormal.MovingContour
import ABCFormal.MovingCutDef
import ABCFormal.ProfileStrongResult

noncomputable section
namespace ABCFormal.MovingWindow
open Complex Set Filter MeasureTheory ProfileModel ProfileModel.Barrier ProfileBox
open scoped Topology Interval

def poleTerm (B : Barrier) (P : ℝ→ℂ) (J : ℝ→ℂ→ℂ) (q x t : ℝ) : ℂ :=
  Complex.exp (-I*(P q)^2*t)*(factor (P q) (B.spatialSlope q (P q))
    (deriv (B.wall q) (P q))*mode (P q) x*J q (P q))

def mainTerm (B : Barrier) (P : ℝ→ℂ) (J : ℝ→ℂ→ℂ)
    (A : ℝ→ℝ→ℂ→ℂ) (q x t : ℝ) : ℂ :=
  poleTerm B P J q x t + t^(-(3/2):ℝ) • fourierLead (A q x 0)

def errorNorm (a : ℝ) (u v : ℝ→ℂ) : ℝ :=
  Real.sqrt (∫ x in (0:ℝ)..a, ‖u x-v x‖^2)

theorem tail_lower (B : Barrier) {J : ℝ→ℂ→ℂ} {j : ℝ} (hj : 0<j)
    (hJ : Tendsto (fun q => ‖J q 0‖) atTop (𝓝 j)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ q in atTop, c ≤ B.K q^2*B.tailNorm J q := by
  let c := B.endpointWeight*j/B.a^2
  have ha := B.well_pos
  have he : 0<B.endpointWeight := div_pos (size_zero_pos ha) (by positivity)
  have hc : 0<c := by dsimp [c]; positivity
  have H := (hJ.const_mul B.endpointWeight).div (B.threshold_wall_limit.pow 2) (pow_ne_zero 2 ha.ne')
  have H' : Tendsto (fun q => B.K q^2*B.tailNorm J q) atTop (𝓝 c) := by
    apply H.congr'
    filter_upwards [B.K_top.eventually_gt_atTop 0] with q hq
    dsimp only [tailNorm,Pi.div_apply]
    rw [div_pow,div_div_eq_mul_div]
    ring
  exact ⟨c/2,by positivity,(H'.eventually (lt_mem_nhds (by linarith : c/2<c))).mono fun _ h => h.le⟩

/-- If two functions have a difference bounded pointwise by M on the open
well, its measured L² norm is at most sqrt(a) M. This direction even handles
the default value of the Bochner integral outside its integrable case. -/
theorem well_norm_le {a M : ℝ} (ha : 0<a) (hM : 0≤M) {u v : ℝ→ℂ}
    (h : ∀ x∈Ioo 0 a, ‖u x-v x‖≤M) :
    errorNorm a u v ≤ Real.sqrt a * M := by
  have hn : ∀ᵐ x : ℝ ∂volume, x≠a := by simp [ae_iff]
  have H : ∫ x in (0:ℝ)..a, ‖u x-v x‖^2 ≤ a*M^2 := by
    rw [intervalIntegral.integral_of_le ha.le]
    calc
      _ ≤ ∫ _x : ℝ in Ioc 0 a, M^2 := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ (fun _ => sq_nonneg _)
        · exact integrableOn_const (s := Ioc 0 a) measure_Ioc_lt_top.ne
        · apply (ae_restrict_iff' measurableSet_Ioc).mpr
          filter_upwards [hn] with x hx hset
          exact pow_le_pow_left₀ (norm_nonneg _) (h x ⟨hset.1,lt_of_le_of_ne hset.2 hx⟩) 2
      _ = a*M^2 := by simp [ha.le]
  rw [errorNorm]
  calc
    _ ≤ Real.sqrt (a*M^2) := Real.sqrt_le_sqrt H
    _ = _ := by rw [Real.sqrt_mul ha.le,Real.sqrt_sq hM]

/-- The relative estimate is uniform over all times in the q-dependent
interval and all positions before integration. -/
theorem from_contour (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {U : ℝ→ℝ→ℝ→ℂ} {J : ℝ→ℂ→ℂ} {A : ℝ→ℝ→ℂ→ℂ}
    (hrep : ∀ᶠ q in atTop, ∀ x∈Ioo 0 B.a, ∀ t, InWindow B P q t →
      U q x t = poleTerm B P J q x t + movingCut A P q x t +
        MovingContour.horizontal (fun z => rootEnergy z*A q x z) (2*Gamma P q) t)
    (hbottom : ∀ᶠ q in atTop, ∀ x∈Ioo 0 B.a,
      (∫ E in Ioi (0:ℝ), ‖rootEnergy (MovingContour.pt E (-(2*Gamma P q)))*
        A q x (MovingContour.pt E (-(2*Gamma P q)))‖) ≤ B.K q^8)
    (hcut : ∀ η : ℝ, 0<η → ∀ᶠ q in atTop, ∀ x∈Icc 0 B.a, ∀ t : ℝ,
      8*B.action q≤Gamma P q*t →
      ‖(B.K q:ℂ)^2*(t^(3/2:ℝ) • movingCut A P q x t-fourierLead (A q x 0))‖<η)
    {j : ℝ} (hj : 0<j) (hJ : Tendsto (fun q => ‖J q 0‖) atTop (𝓝 j)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ t, InWindow B P q t →
      errorNorm B.a (fun x => U q x t) (fun x => mainTerm B P J A q x t) ≤
        ε*(B.tailNorm J q*t^(-(3/2):ℝ)) := by
  obtain ⟨c,hc,hcq⟩ := tail_lower B hj hJ
  intro ε hε
  let η := ε*c/(2*Real.sqrt B.a)
  have ha := B.well_pos
  have hs := Real.sqrt_pos.mpr ha
  have hη : 0<η := by dsimp [η]; positivity
  filter_upwards [hrep,hbottom,hcut η hη,horizontal_scale B hP 1 η hη,
    window_pos_eventually B hP,B.K_top.eventually_gt_atTop 0,hcq] with q hR hB hV hH hT hK hd
  intro t ht
  have ht0 := hT t ht
  let k := B.K q
  let T := t^(3/2:ℝ)
  have hk : 0<k := hK
  have hTpos : 0<T := Real.rpow_pos_of_pos ht0 _
  have hneg : t^(-(3/2):ℝ)=T⁻¹ := Real.rpow_neg ht0.le _
  have hbound (x : ℝ) (hx : x∈Ioo 0 B.a) :
      ‖U q x t-mainTerm B P J A q x t‖ ≤ 2*η/(k^2*T) := by
    let V := movingCut A P q x t
    let H := MovingContour.horizontal (fun z => rootEnergy z*A q x z) (2*Gamma P q) t
    let L := fourierLead (A q x 0)
    have hv := hV x ⟨hx.1.le,hx.2.le⟩ t ht.1
    rw [norm_mul,norm_pow,Complex.norm_of_nonneg hk.le] at hv
    change k^2*‖T • V - L‖<η at hv
    have hh := MovingContour.norm_horizontal_le (fun z => rootEnergy z*A q x z) (2*Gamma P q) t
    have hb := hh.trans (mul_le_mul_of_nonneg_left (hB x hx) (Real.exp_pos _).le)
    have he : (-(2*Gamma P q))*t = -2*(Gamma P q*t) := by ring
    rw [he] at hb
    have hscale : k^2*T*‖H‖ ≤ η := by
      calc
        _ ≤ k^2*T*(Real.exp (-2*(Gamma P q*t))*k^8) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 1*k^10*T*Real.exp (-2*(Gamma P q*t)) := by ring
        _ ≤ η := (hH t ht).le
    have hdist : T*‖V-T⁻¹ • L‖=‖T • V - L‖ := by
      calc
        _ = ‖T • (V-T⁻¹ • L)‖ := by rw [norm_smul,Real.norm_of_nonneg hTpos.le]
        _ = _ := by rw [smul_sub,smul_smul,mul_inv_cancel₀ hTpos.ne',one_smul]
    rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hk) hTpos),hR x hx t ht,mainTerm,hneg]
    change ‖_+V+H-(_+T⁻¹ • L)‖*_≤_
    rw [show poleTerm B P J q x t+V+H-(poleTerm B P J q x t+T⁻¹ • L)=(V-T⁻¹ • L)+H by abel]
    have htri := mul_le_mul_of_nonneg_right (norm_add_le (V-T⁻¹ • L) H) (mul_pos (sq_pos_of_pos hk) hTpos).le
    nlinarith only [htri,hscale,mul_le_mul_of_nonneg_left hdist.le (sq_nonneg k),hv.le]
  calc
    _ ≤ Real.sqrt B.a*(2*η/(k^2*T)) := well_norm_le ha (by positivity) hbound
    _ = (ε*c/k^2)*T⁻¹ := by dsimp [η]; field_simp
    _ ≤ ε*(B.tailNorm J q*t^(-(3/2):ℝ)) := by
      rw [hneg,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hTpos.le)
      rw [div_le_iff₀ (sq_pos_of_pos hk)]
      nlinarith only [mul_le_mul_of_nonneg_left hd hε.le]

end ABCFormal.MovingWindow
