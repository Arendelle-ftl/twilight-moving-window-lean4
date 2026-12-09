import ABCFormal.CapSpectrumIdentity
import ABCFormal.StripDecay

/-! Full continuum Fourier tails for the normalized capped square-well
preparation, including its semi-infinite evanescent exterior. -/
noncomputable section
open Filter Set MeasureTheory Real Complex Twilight
open scoped Topology
namespace ABCFormal.CapWave
open ABCFormal.Square

private theorem cap_transfer_high {s b L t : ℝ} {z : ℂ} (ht : 1≤t) (htx : t^2=z.re)
    (hs : 2*s^2 ≤ z.re) (hb : 2*b^2≤z.re) (hi : |z.im|≤1) :
    ‖V s b L z‖ ≤ 13*Real.exp |L| * Real.exp 1 := by
  have ht' : 0<t := by linarith
  have hx1 : 1≤z.re := by nlinarith [sq_nonneg (t-1)]
  have hzn : ‖z‖≤z.re+1 := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg (by linarith : 0≤z.re)] at h
    linarith
  have hn : ‖(b:ℂ)^2-z‖ ≤ 3*t^2 := by
    have h := norm_sub_le ((b:ℂ)^2) z
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
    linarith
  obtain ⟨hc,hu⟩ := well_high (s:=s) (x:=1) ht htx hs hi
  rw [abs_one] at hc hu
  obtain ⟨hd,hv⟩ := well_high (s:=b) (x:=L) ht htx hb hi
  apply (norm_add_le _ _).trans
  simp only [norm_mul]
  calc
    _ ≤ (3*t^2)*(2*Real.exp |L|/t)*(2*Real.exp 1/t)+Real.exp |L| *Real.exp 1 :=
      add_le_add (mul_le_mul (mul_le_mul hn hv (norm_nonneg _) (by positivity)) hu (norm_nonneg _) (by positivity))
        (mul_le_mul hd hc (norm_nonneg _) (by positivity))
    _ = _ := by field_simp; ring

/-- Full-space projection on the normalized cap at source and detector. -/
def capSurvivalFactor (s b L a K : ℝ) (z : ℂ) : ℂ :=
  capSpectrum s b L a K z ^ 2 / ((Real.pi:ℂ)*delta s b L z*(Real.sqrt (capNormSq a K):ℂ)^2)

set_option maxHeartbeats 1200000 in
theorem cap_high_uniform_of_identity {s b L a K : ℝ} (M : ℝ) (hK : 0<K)
    (hN : 0<Real.sqrt (capNormSq a K))
    (H : ∀ z : ℂ, (K:ℂ)^2+z≠0 →
      (((a^2+s^2:ℝ):ℂ)-z)*((K:ℂ)^2+z)*capSpectrum s b L a K z =
      (b:ℂ)^2*((Real.sin a*Real.exp (-(K*L)):ℝ):ℂ)*((K:ℂ)*U s b L z+V s b L z)) :
    ∃ R C : ℝ, 1≤R ∧ 0≤C ∧ ∀ x : ℝ, |x| ≤ M → ∀ z : ℂ, R≤z.re → |z.im|≤1 →
      1/2≤‖delta s b L z‖ ∧ ‖energySqrt z*capPointFactor s b L x a K z‖≤C/z.re^2 ∧
      ‖energySqrt z*capSurvivalFactor s b L a K z‖≤C/z.re^2 := by
  obtain ⟨R₀,C₀,hR₀,_,hh⟩ := high_strip_control s b L
  let R := R₀+2*(s^2+b^2+a^2)
  let E := a^2+s^2
  let P := Real.exp |L| *Real.exp 1
  let J := ‖(b:ℂ)^2*((Real.sin a*Real.exp (-(K*L)):ℝ):ℂ)‖*((4*K+13)*P)
  let N := Real.sqrt (capNormSq a K)
  let C := 16*Real.exp M *J/(Real.pi*N)
  let C₂ := 16*J^2/(Real.pi*N^2)
  have hJ : 0≤J := by dsimp [J,P]; positivity
  have hP : 0≤P := by dsimp [P];positivity
  have hC : 0≤C := by dsimp [C,N];positivity
  have hC₂ : 0≤C₂ := by dsimp [C₂,N]; positivity
  refine ⟨R,C+C₂,(by dsimp [R];linarith [sq_nonneg s,sq_nonneg b,sq_nonneg a]),add_nonneg hC hC₂,?_⟩
  intro x hxM z hz hi
  have h0 : R₀≤z.re := by dsimp [R] at hz;linarith [sq_nonneg s,sq_nonneg b,sq_nonneg a]
  have hz1 := hR₀.trans h0
  have hzp : 0<z.re := by linarith
  have hE : 2*E≤z.re := by dsimp [E,R] at *;linarith [sq_nonneg b]
  have hs : 2*s^2≤z.re := by dsimp [R] at hz;linarith [sq_nonneg b,sq_nonneg a]
  have hb : 2*b^2≤z.re := by dsimp [R] at hz;linarith [sq_nonneg s,sq_nonneg a]
  let t := Real.sqrt z.re
  have htx : t^2=z.re := Real.sq_sqrt hzp.le
  have ht : 1≤t := by dsimp [t];exact Real.one_le_sqrt.mpr hz1
  have ht' : 0<t := by linarith
  have hU := U_high (L:=L) ht htx hs hb hi
  have hV := cap_transfer_high (L:=L) ht htx hs hb hi
  have hU' : ‖U s b L z‖≤4*P := by
    exact hU.trans ((div_le_self (by positivity) ht).trans_eq (by dsimp [P];ring))
  have hsum : ‖(K:ℂ)*U s b L z+V s b L z‖≤(4*K+13)*P := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]
    apply (add_le_add (mul_le_mul_of_nonneg_left hU' hK.le) hV).trans_eq
    dsimp [P];ring
  have hQ : z.re≤‖(K:ℂ)^2+z‖ := by
    have h := Complex.re_le_norm ((K:ℂ)^2+z)
    simp only [←Complex.ofReal_pow,Complex.add_re,Complex.ofReal_re] at h ⊢
    linarith [sq_nonneg K]
  have hQn : (K:ℂ)^2+z≠0 := norm_pos_iff.mp (hzp.trans_le hQ)
  have hW : z.re/2≤‖(E:ℂ)-z‖ := by
    have h := Complex.abs_re_le_norm ((E:ℂ)-z)
    rw [Complex.sub_re,Complex.ofReal_re,abs_of_nonpos (by linarith)] at h
    linarith
  have hI := congrArg norm (H z hQn)
  simp only [norm_mul] at hI
  have hJ' : ‖(E:ℂ)-z‖*‖(K:ℂ)^2+z‖*‖capSpectrum s b L a K z‖ ≤ J := by
    unfold J
    rw [norm_mul]
    exact hI.le.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hsum' : ‖capSpectrum s b L a K z‖*z.re^2 ≤ 2*J := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul hW hQ hzp.le (norm_nonneg _)) (norm_nonneg (capSpectrum s b L a K z))
    linarith only [show (z.re/2*z.re)*‖capSpectrum s b L a K z‖≤J from h.trans hJ',
      show (z.re/2*z.re)*‖capSpectrum s b L a K z‖=‖capSpectrum s b L a K z‖*z.re^2/2 by ring]
  have hroot : ‖energySqrt z‖≤2*t := by
    have hsq : ‖energySqrt z‖^2=‖z‖ := by rw [←norm_pow,energySqrt_sq]
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hzp] at h
    nlinarith [norm_nonneg (energySqrt z),sq_nonneg (‖energySqrt z‖-2*t)]
  have hx := (well_high (s:=s) (x:=x) ht htx hs hi).2
  have hX : ‖energySqrt z‖*‖well s x z‖≤4*Real.exp |x| := by
    apply (mul_le_mul hroot hx (norm_nonneg _) (by positivity)).trans_eq
    field_simp; ring
  have hXM : ‖energySqrt z‖*‖well s x z‖ ≤ 4*Real.exp M :=
    hX.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxM) (by norm_num))
  have hlow := (hh z h0 hi).1
  refine ⟨hlow,?_,?_⟩
  · apply le_trans _ (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC₂) (sq_nonneg z.re))
    rw [capPointFactor,norm_mul,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos hN]
    have hd : 0<Real.pi*‖delta s b L z‖*N := mul_pos (mul_pos Real.pi_pos (by linarith)) hN
    rw [le_div_iff₀ (sq_pos_of_pos hzp)]
    have hhbound := mul_le_mul hXM hsum' (by positivity) (by positivity)
    change _≤C
    unfold C
    calc
      _ = (‖energySqrt z‖*‖well s x z‖)*(‖capSpectrum s b L a K z‖*z.re^2)/(Real.pi*‖delta s b L z‖*N) := by dsimp only [N];ring
      _ ≤ (4*Real.exp M *(2*J))/(Real.pi*(1/2)*N) := div_le_div₀ (by positivity) hhbound (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow Real.pi_pos.le) hN.le)
      _ = _ := by ring

  · apply le_trans _ (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) (sq_nonneg z.re))
    rw [capSurvivalFactor,norm_mul,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos hN,le_div_iff₀ (sq_pos_of_pos hzp)]
    have htt : t≤z.re^2 := by
      have h1 : t≤t^2 := by nlinarith [mul_nonneg ht'.le (sub_nonneg.mpr ht)]
      have h2 : z.re≤z.re^2 := by nlinarith [mul_nonneg hzp.le (sub_nonneg.mpr hz1)]
      exact h1.trans (htx ▸ h2)
    have hn : ‖energySqrt z‖ * ‖capSpectrum s b L a K z‖ ≤ 4*J := by
      have h := mul_le_mul_of_nonneg_right (hroot.trans (mul_le_mul_of_nonneg_left htt (by norm_num))) (norm_nonneg (capSpectrum s b L a K z))
      linarith only [h,hsum',show 2*z.re^2*‖capSpectrum s b L a K z‖=2*(‖capSpectrum s b L a K z‖*z.re^2) by ring]
    calc
      _ = (‖energySqrt z‖*‖capSpectrum s b L a K z‖)*(‖capSpectrum s b L a K z‖*z.re^2)/
          (Real.pi*‖delta s b L z‖*N^2) := by dsimp only [N];ring
      _ ≤ (4*J*(2*J))/(Real.pi*(1/2)*N^2) := div_le_div₀ (by positivity) (mul_le_mul hn hsum' (by positivity) (by positivity))
        (by dsimp [N];positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow Real.pi_pos.le) (sq_nonneg _))
      _ = _ := by dsimp [C₂];ring

theorem cap_high_of_identity {s b L x a K : ℝ} (hK : 0<K)
    (hN : 0<Real.sqrt (capNormSq a K))
    (H : ∀ z : ℂ, (K:ℂ)^2+z≠0 →
      (((a^2+s^2:ℝ):ℂ)-z)*((K:ℂ)^2+z)*capSpectrum s b L a K z =
      (b:ℂ)^2*((Real.sin a*Real.exp (-(K*L)):ℝ):ℂ)*((K:ℂ)*U s b L z+V s b L z)) :
    ∃ R C : ℝ, 1≤R ∧ 0≤C ∧ ∀ z : ℂ, R≤z.re → |z.im|≤1 →
      1/2≤‖delta s b L z‖ ∧ ‖energySqrt z*capPointFactor s b L x a K z‖≤C/z.re^2 ∧
      ‖energySqrt z*capSurvivalFactor s b L a K z‖≤C/z.re^2 := by
  obtain ⟨R,C,hR,hC,h⟩ := cap_high_uniform_of_identity |x| hK hN H
  exact ⟨R,C,hR,hC,h x le_rfl⟩

theorem square_full_endpoint {s b L R C : ℝ} {A : ℂ → ℂ}
    (hs : 0≤s) (hb : 0<b) (hL : 0<L) (hR : 1≤R) (hC : 0≤C)
    (hA : ∀ z : ℂ, 0≤z.re → delta s b L z≠0 → AnalyticAt ℂ A z)
    (hh : ∀ z : ℂ, R≤z.re → |z.im|≤1 → 1/2≤‖delta s b L z‖ ∧ ‖energySqrt z*A z‖≤C/z.re^2) :
    Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier (fun z => energySqrt z*A z) t)
      atTop (𝓝 (fourierLead (A 0))) := by
  obtain ⟨c,d',hc,hd',hδ⟩ := delta_compact_strip hs hb hL R (by linarith)
  let d := min d' 1
  have hd : 0<d := lt_min hd' (by norm_num)
  let S := Ici 0 ×ℂ Icc (-d) 0
  have hstrip {z : ℂ} (hz : z∈S) : |z.im| ≤ d := by rw [abs_of_nonpos hz.2.2]; linarith [hz.2.1]
  have hne {z : ℂ} (hz : z∈S) : delta s b L z ≠ 0 := by
    by_cases hr : z.re≤R
    · have h := hδ z ⟨hz.1,hr⟩ ((hstrip hz).trans (min_le_left ..))
      rintro hz'
      rw [hz',zero_re] at h
      linarith
    · exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
        (hh z (not_le.mp hr).le ((hstrip hz).trans (min_le_right ..))).1)
  have han {z : ℂ} (hz : z∈S) : AnalyticAt ℂ A z := hA z hz.1 (hne hz)
  let ρ := fun z => rootEnergy z*A z
  have hρ : ContinuousOn ρ S := fun z hz =>
    ((rootEnergy_regular hz.1).mul (han hz).continuousAt).continuousWithinAt
  have hdiff : DifferentiableOn ℂ ρ (Ioi 0 ×ℂ Ioo (-d) 0) := by
    intro z hz
    have hz' : z∈S := ⟨(show 0<z.re from hz.1).le,hz.2.1.le,hz.2.2.le⟩
    exact ((differentiableAt_id.cpow_const (c:=(1/2:ℂ)) (Or.inl hz.1)).mul
      (han hz').differentiableAt).differentiableWithinAt
  let f := fun u : ℝ => ((-u:ℝ):ℂ)*I
  have hf : Continuous f := Complex.continuous_ofReal.comp continuous_neg |>.mul continuous_const
  have hfS {u : ℝ} (hu : u∈Icc 0 d) : f u∈S := by
    change 0 ≤ (f u).re ∧ -d ≤ (f u).im ∧ (f u).im ≤ 0
    simpa [f] using (show 0 ≤ (0:ℝ) ∧ -d ≤ -u ∧ -u ≤ 0 from ⟨le_rfl,neg_le_neg hu.2,neg_nonpos.mpr hu.1⟩)
  let F := fun u => rootEnergy (-I)*A (f u)
  have hF : ContinuousOn F (Icc 0 d) := fun u hu =>
    (continuousAt_const.mul ((han (hfS hu)).continuousAt.comp hf.continuousAt)).continuousWithinAt
  have hleft (u : ℝ) (hu : u∈Icc 0 d) : ρ (f u) = (Real.sqrt u:ℂ)*F u := by
    dsimp only [ρ,F,f]
    rw [rootEnergy_rotated u hu.1]; ring
  obtain ⟨B,hBi,hBl,hB⟩ := ABCFormal.strip_decay_majorant hR hC hρ (fun z hz hy => by
    have hzp : 0<z.re := by linarith
    have hn := (hh z hz ((hstrip (z:=z) ⟨hzp.le,hy⟩).trans (min_le_right ..))).2
    let t := Real.sqrt z.re
    have ht : 1≤t := Real.one_le_sqrt.mpr (hR.trans hz)
    have hh' := (le_div_iff₀ (sq_pos_of_pos hzp)).mp hn
    change ‖energySqrt z*A z‖*t^3≤C
    apply le_trans _ hh'
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [←show t^2=z.re from Real.sq_sqrt hzp.le]
    nlinarith [mul_nonneg (show 0≤t^3 by positivity) (sub_nonneg.mpr ht)])
  have H := fullFourier_strip_endpoint hd hρ hdiff hF hleft hBi hBl hB
  simpa only [ρ,fourierLead,F,f,neg_zero,ofReal_zero, zero_mul] using! H

theorem cap_full_endpoints {s b L x a K : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (hK : 0<K) (hN : 0<Real.sqrt (capNormSq a K))
    (hdisp : b^2-K^2=a^2+s^2) (hmatch : a*Real.cos a = -K*Real.sin a) :
    let property := fun A : ℂ→ℂ =>
      Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier (fun z => energySqrt z*A z) t)
        atTop (𝓝 (fourierLead (A 0)))
    property (capPointFactor s b L x a K) ∧ property (capSurvivalFactor s b L a K) := by
  obtain ⟨R,C,hR,hC,hh⟩ := cap_high_of_identity (x:=x) (L:=L) hK hN (capSpectrum_identity hK hdisp hmatch)
  have hn (z : ℂ) (hz : 0≤z.re) : (K:ℂ)^2+z≠0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [←Complex.ofReal_pow,Complex.add_re,Complex.ofReal_re,Complex.zero_re] at he
    linarith [sq_pos_of_pos hK]
  constructor
  · apply square_full_endpoint hs hb hL hR hC _ (fun z hz hi => ⟨(hh z hz hi).1,(hh z hz hi).2.1⟩)
    intro z hz hδ
    exact ((well_analytic ..).mul (capSpectrum_analytic hL.le (hn z hz))).div
      ((analyticAt_const.mul (delta_analytic ..)).mul analyticAt_const)
      (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hδ) (Complex.ofReal_ne_zero.mpr hN.ne'))
  · apply square_full_endpoint hs hb hL hR hC _ (fun z hz hi => ⟨(hh z hz hi).1,(hh z hz hi).2.2⟩)
    intro z hz hδ
    exact ((capSpectrum_analytic hL.le (hn z hz)).pow 2).div
      ((analyticAt_const.mul (delta_analytic ..)).mul analyticAt_const)
      (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hδ)
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hN.ne')))

/-- Both true all-energy Fourier integrals have a nonzero leading term for
all sufficiently high physical ground-state preparations, at fixed offset
and width. The well interior point has regular mode evaluated at x. -/
theorem capped_first_full_endpoints {s L x : ℝ} (hs : 0≤s) (hL : 0<L) (hx : 0<x) :
    ∀ᶠ b : ℝ in atTop,
      let property := fun A : ℂ→ℂ => fourierLead (A 0)≠0 ∧
        Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier (fun z => energySqrt z*A z) t)
          atTop (𝓝 (fourierLead (A 0)))
      property (capPointFactor s b L x (capA s b) (capK s b)) ∧
      property (capSurvivalFactor s b L (capA s b) (capK s b)) := by
  have hnorm := (capNormSq_limit s).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hNormPos hnorm,cap_parameters_equations s,capped_first_window_endpoint hs hL hx,
    eventually_gt_atTop (0:ℝ)] with b hn he hP hb
  obtain ⟨hp,hS⟩ := cap_full_endpoints (x:=x) hs hb hL he.1 hn he.2.1 he.2.2
  have hP0 := (fourierLead_ne_zero_iff _).mp hP.1
  have hnum : capSpectrum s b L (capA s b) (capK s b) 0≠0 := by
    exact fun hz => hP0 (by simp [capPointFactor,hz])
  have hδ : delta s b L 0≠0 := by rw [delta_zero hb.ne'];exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (slope_pos hs hb hL).ne')
  exact ⟨⟨hP.1,hp⟩,⟨(fourierLead_ne_zero_iff _).mpr (div_ne_zero (pow_ne_zero 2 hnum)
    (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hδ)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hn.ne')))),hS⟩⟩
where
  hNormPos {s : ℝ} (ha : ∀ᶠ b : ℝ in atTop, 0<capNormSq (capA s b) (capK s b)) :
      ∀ᶠ b : ℝ in atTop, 0<Real.sqrt (capNormSq (capA s b) (capK s b)) :=
    ha.mono (fun _ h => Real.sqrt_pos.mpr h)

end ABCFormal.CapWave
