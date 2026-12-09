import ABCFormal.ProfileActionHigh
import ABCFormal.CompactProjection
import ABCFormal.SquareAxis

/-! Entire positive energy ray for a boxed state behind any bounded
finite-jump repulsive barrier. Fixed-parameter high-frequency constants
are independent of the energy or momentum integration variable. -/
noncomputable section
namespace ABCFormal.ProfileEndpoint
open Set Complex Filter MeasureTheory ProfileTransfer ProfileBox
open scoped Topology Interval ComplexConjugate
variable {V : ℝ→ℝ} (f g : Column V)

theorem profile_bounded {V : ℝ→ℝ} (h : FiniteProfile V) (d : ℝ) :
    ∃ M : ℝ, ∀ x∈Icc 0 d, ‖V x‖≤M := by
  induction h with
  | smooth h => exact isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  | @glue U V s _ hv ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv.continuousOn (s:=Icc 0 d))
    refine ⟨max A B,fun x hx => ?_⟩
    by_cases h : s≤x
    · simpa only [ite_eq_left h] using (hB x hx).trans (le_max_right A B)
    · simpa only [ite_eq_right h] using (hA x hx).trans (le_max_left A B)

theorem real_axis_nonzero {a d : ℝ} (hd : 0≤d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (F0 : jost f g a d 0≠0) {e : ℝ} (he : 0≤e) :
    delta f g a d (e:ℂ)≠0 := by
  rcases he.eq_or_lt with he|he
  · rw [← he,ofReal_zero]
    have H := pair f g a d 0
    simp only [neg_zero,zero_pow (by decide : (2:ℕ)≠0)] at H
    rw [← H]; exact mul_ne_zero F0 F0
  let r := Real.sqrt e
  let p : ℂ := r
  have hp : p≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr he).ne'
  have hpe : p^2=(e:ℂ) := by dsimp [p,r];exact_mod_cast Real.sq_sqrt he.le
  have hc : conj p=p := Complex.conj_ofReal _
  let E := fun _ : ℝ => f
  let S := fun _ : ℝ => g
  have hr := ProfileBasis.realTransfer (V:=fun _ => V) E S (fun _ => hf) (fun _ => hg) hd
  have h1 := hr.realA 0 p
  have h2 := hr.realB 0 p
  have h3 := hr.realC 0 p
  have h4 := hr.realD 0 p
  simp only [hc,ProfileBasis.entries,E,S,hpe] at h1 h2 h3 h4
  have hcon : conj (jost f g a d p)=jost f g a d (-p) := by
    simp only [jost,exitD,exitY,neg_sq,hpe,Square.well_real,Square.wellD_real,
      map_sub,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,hc,← h1,← h2,← h3,← h4]
    ring
  have hw := slope_wedge f g a d p (by
    simpa [ProfileBasis.entries,E,S,mul_comm] using hr.det 0 p)
  have hn : jost f g a d p≠0 := by
    intro h
    rw [← hcon,h,map_zero] at hw
    simp [hp,Complex.I_ne_zero] at hw
  rw [← hpe,← pair,← hcon]
  exact mul_ne_zero hn ((map_ne_zero _).mpr hn)

theorem scaled_projection (a : ℝ) (ha : 0<a) {p : ℂ} (hp : p≠0) :
    ((freq a:ℂ)^2-p^2)*projection a (p^2) = (scale a:ℂ)*mode p a := by
  let k : ℂ := freq a
  let A : ℂ := Real.sqrt (2/a)
  let W := fun x : ℂ => cos (p*x)*sin (k*x)-k/p*sin (p*x)*cos (k*x)
  have hd (x : ℂ) : HasDerivAt W ((k^2-p^2)*(sin (p*x)/p*sin (k*x))) x := by
    have h1 := (hasDerivAt_id x).const_mul p
    have h2 := (hasDerivAt_id x).const_mul k
    apply ((h1.ccos.mul h2.csin).sub ((h1.csin.const_mul (k/p)).mul h2.ccos)).congr_deriv
    dsimp
    field_simp [hp]; ring
  have hcont : Continuous (fun x : ℝ => (k^2-p^2)*(sin (p*x)/p*sin (k*x))) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=a)
    (fun x _ => (hd (x:ℂ)).comp_ofReal) (hcont.intervalIntegrable 0 a)
  have hka : k*(a:ℂ)=(Real.pi:ℂ) := by dsimp [k];exact_mod_cast freq_mul ha
  simp only [W,Complex.ofReal_zero,mul_zero,Complex.cos_zero,Complex.sin_zero,mul_one,
    mul_zero,sub_zero,sub_self,hka,Complex.sin_pi,Complex.cos_pi,mul_neg,
    zero_sub,neg_neg,intervalIntegral.integral_const_mul] at hi
  have he (x : ℝ) : mode p x*(box a x:ℂ)=A*(sin (p*x)/p*sin (k*x)) := by
    simp only [mode_eq hp,box,A,k,ofReal_mul,ofReal_sin]
    ring
  rw [projection_sq,overlap]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,mode_eq hp]
  simp only [scale,ofReal_mul]
  change (k^2-p^2)*(A*_)=(k*A)*(sin (p*a)/p)
  rw [mul_left_comm,hi]
  ring

private theorem high_density {a d : ℝ} (ha : 0<a) (hd : 0≤d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (hV : FiniteProfile V) (x : ℝ) :
    ∃ R C : ℝ, 1≤R ∧ 0≤C ∧ ∀ z : ℂ, R≤z.re → |z.im|≤1 →
      delta f g a d z ≠ 0 ∧ ‖rootEnergy z*density f g a d x z‖*(Real.sqrt z.re)^3 ≤ C := by
  obtain ⟨P,K,hP,hK,H⟩ := high_transfer f g ha.le hd hf hg (profile_bounded hV d)
  let A := Real.exp |a|
  let X := Real.exp |x|
  have hA : 0<A := Real.exp_pos _
  have hX : 0<X := Real.exp_pos _
  let k := freq a
  let B := 2*scale a*A
  have hB : 0<B := mul_pos (mul_pos (by norm_num) (scale_pos ha)) hA
  let R := P^2+2*k^2+1
  refine ⟨R,X*B/(Real.pi*(1/K)^2),by dsimp [R]; nlinarith [sq_nonneg P,sq_nonneg k],by positivity,?_⟩
  intro z hz hi
  let p := rootEnergy z
  have hR : P^2≤z.re := by dsimp [R] at hz; nlinarith [sq_nonneg k]
  obtain ⟨hsq,hsp,hpN,hpi⟩ := Compact.high_energy_root hP hR hi
  change p^2=z at hsq
  have hn : 0<‖p‖ := lt_of_lt_of_le (by linarith : 0<P) hpN
  have hpn := norm_pos_iff.mp hn
  have hpos : 0<z.re := by nlinarith [sq_nonneg k]
  have hδ : (1/K)^2≤‖delta f g a d z‖ := by
    rw [← hsq,← pair,norm_mul,pow_two]
    exact mul_le_mul (H p hpi hpN).2 (H (-p) (by simpa using hpi) (by simpa using hpN)).2
      (by positivity) (norm_nonneg _)
  have hdel : delta f g a d z≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0<(1/K)^2) hδ)
  have mode_bound (l : ℝ) : ‖p‖*‖mode p l‖ ≤ Real.exp |l| := by
    rw [mode_eq hpn,norm_div,← mul_div_assoc,mul_div_cancel_left₀ _ hn.ne']
    apply (Twilight.norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul]
    simpa using mul_le_mul_of_nonneg_right hpi (abs_nonneg l)
  have hk : ‖p‖^2/2 ≤ ‖(k:ℂ)^2-p^2‖ := by
    have hp2 : 2*k^2 ≤ ‖p^2‖ := by
      rw [hsq];apply le_trans _ (Complex.re_le_norm _);dsimp [R] at hz;nlinarith [sq_nonneg P]
    have hs := norm_sub_norm_le (p^2) ((k:ℂ)^2)
    rw [norm_sub_rev,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
    rw [norm_pow] at hp2
    linarith
  have hJ := congrArg norm (scaled_projection a ha hpn)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos ha)] at hJ
  have hJ' : ‖p‖^3*‖projection a (p^2)‖ ≤ B := by
    have hh := mul_le_mul_of_nonneg_right hk (norm_nonneg (projection a (p^2)))
    change _ ≤ ‖(freq a:ℂ)^2-p^2‖*_ at hh
    rw [hJ] at hh
    have h := mul_le_mul_of_nonneg_left hh hn.le
    dsimp [B,A]
    nlinarith only [h,mul_le_mul_of_nonneg_left (mode_bound a) (scale_pos ha).le]
  refine ⟨hdel,?_⟩
  change ‖p*density f g a d x z‖*_ ≤ _
  rw [density,norm_mul,norm_div,norm_mul,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le, ← hsq,mode_energy]
  have h4 := mul_le_mul (mode_bound x) hJ' (mul_nonneg (pow_nonneg hn.le _) (norm_nonneg _)) hX.le
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg z.re) hsp 3
  calc
    _ ≤ (‖p‖*‖mode p x‖*(‖p‖^3*‖projection a (p^2)‖)) / (Real.pi*‖delta f g a d (p^2)‖) := by
      calc
        _ ≤ ‖p‖*(‖mode p x‖*‖projection a (p^2)‖ / (Real.pi*‖delta f g a d (p^2)‖))*‖p‖^3 :=
          mul_le_mul_of_nonneg_left (by simpa [hsq] using h3) (by positivity)
        _ = _ := by ring
    _ ≤ _ := div_le_div₀ (by positivity) h4 (by positivity)
      (mul_le_mul_of_nonneg_left (by simpa [hsq] using hδ) Real.pi_pos.le)

theorem axis_strip {a d : ℝ} (hd : 0≤d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (h0 : jost f g a d 0≠0) (X : ℝ) : ∃ r : ℝ, 0<r ∧ ∀ z : ℂ,
      z.re∈Icc 0 X → |z.im|≤r → delta f g a d z≠0 := by
  let S := Complex.ofReal '' Icc 0 X
  have hs : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hc : Continuous (delta f g a d) := continuous_iff_continuousAt.mpr (fun z => (delta_analytic f g a d z).continuousAt)
  have hop : IsOpen {z : ℂ | delta f g a d z ≠0} := isOpen_ne_fun hc continuous_const
  obtain ⟨d,hd,hd'⟩ := hs.exists_cthickening_subset_open hop (by
    rintro _ ⟨x,hx,rfl⟩; exact real_axis_nonzero f g hd hf hg h0 hx.1)
  refine ⟨d,hd,?_⟩
  intro z hz hi
  apply hd'
  apply Metric.mem_cthickening_of_dist_le z (z.re:ℂ) d S ⟨z.re,hz,rfl⟩
  have eq : z-(z.re:ℂ)=(z.im:ℂ)*I := by apply Complex.ext <;> simp
  simpa only [dist_eq_norm,eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using hi

/-- Whole-ray endpoint for a prepared density from its high-energy bound
and energy analyticity, using the barrier's actual zero-free strip. -/
theorem full_from_high {a d : ℝ} (hd : 0≤d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (h0 : jost f g a d 0≠0) {A : ℂ→ℂ}
    (han : ∀ z, 0≤z.re → delta f g a d z≠0 → AnalyticAt ℂ A z)
    (hh : ∃ X C : ℝ, 1≤X ∧ 0≤C ∧ ∀ z : ℂ, X≤z.re → |z.im|≤1 →
      delta f g a d z≠0 ∧ ‖rootEnergy z*A z‖*(Real.sqrt z.re)^3≤C) :
    Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier (fun z => rootEnergy z*A z) t)
      atTop (𝓝 (fourierLead (A 0))) := by
  obtain ⟨X,C,hX,hC,H⟩ := hh
  obtain ⟨D,hD,H'⟩ := axis_strip f g hd hf hg h0 X
  let r := min D 1
  have hd0 : 0<r := lt_min hD zero_lt_one
  let S := Ici 0 ×ℂ Icc (-r) 0
  have him {z : ℂ} (hz : z∈S) : |z.im|≤r := by rw [abs_of_nonpos hz.2.2]; linarith [hz.2.1]
  have an {z : ℂ} (hz : z∈S) : AnalyticAt ℂ A z := by
    have hdel : delta f g a d z≠0 := by
      by_cases hl : z.re≤X
      · exact H' z ⟨hz.1,hl⟩ ((him hz).trans (min_le_left ..))
      exact (H z (not_le.mp hl).le ((him hz).trans (min_le_right ..))).1
    exact han z hz.1 hdel
  let ρ := fun z => rootEnergy z*A z
  have cρ : ContinuousOn ρ S := fun z hz => ((rootEnergy_regular hz.1).mul (an hz).continuousAt).continuousWithinAt
  have dρ : DifferentiableOn ℂ ρ (Ioi 0 ×ℂ Ioo (-r) 0) := by
    intro z hz
    have hsz : z∈S := ⟨(show 0<z.re from hz.1).le,hz.2.1.le,hz.2.2.le⟩
    exact ((differentiableAt_id.cpow_const (c:=(1/2:ℂ)) (Or.inl hz.1)).mul (an hsz).differentiableAt).differentiableWithinAt
  let f := fun s : ℝ => ((-s:ℝ):ℂ)*I
  have cf : Continuous f := (Complex.continuous_ofReal.comp continuous_neg).mul continuous_const
  have mem {s : ℝ} (hs : s∈Icc 0 r) : f s∈S := by
    change 0≤(f s).re ∧ -r≤(f s).im ∧ (f s).im≤0
    simpa [f] using (show 0≤(0:ℝ) ∧ -r≤ -s ∧ -s≤0 from ⟨le_rfl,neg_le_neg hs.2,neg_nonpos.mpr hs.1⟩)
  let G := fun s => rootEnergy (-I)*A (f s)
  have cG : ContinuousOn G (Icc 0 r) := fun s hs => (continuousAt_const.mul ((an (mem hs)).continuousAt.comp cf.continuousAt)).continuousWithinAt
  have left (s : ℝ) (hs : s∈Icc 0 r) : ρ (f s)=(Real.sqrt s:ℂ)*G s := by
    dsimp [ρ,G,f]; rw [rootEnergy_rotated s hs.1]; ring
  obtain ⟨B,hI,hlim,hb⟩ := strip_decay_majorant hX hC cρ (fun z hx hy =>
    (H z hx ((him (z:=z) ⟨(by linarith : 0≤z.re),hy⟩).trans (min_le_right ..))).2)
  have h := fullFourier_strip_endpoint hd0 cρ dρ cG left hI hlim hb
  simpa only [ρ,G,f,fourierLead,neg_zero,Complex.ofReal_zero,zero_mul] using! h
/-- Fixed-q, unwindowed real Fourier transform on the full true continuum.
The explicit strip and integrable high-energy bounds are obtained from the
barrier propagation and the sine source itself. -/
theorem full_boxed_endpoint {a d : ℝ} (ha : 0<a) (hd : 0≤d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (hV : FiniteProfile V) (h0 : jost f g a d 0≠0) {x : ℝ} (hx : 0<x) :
    fourierLead (density f g a d x 0)≠0 ∧
    Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier
      (fun z => rootEnergy z*density f g a d x z) t) atTop
      (𝓝 (fourierLead (density f g a d x 0))) := by
  refine ⟨(boxed_endpoint f g ha d hx h0).1,?_⟩
  apply full_from_high f g hd hf hg h0 _ (high_density f g ha hd hf hg hV x)
  intro z _ hdel
  exact ((Square.well_analytic 0 x z).mul (projection_analytic ha.le z)).div
    (analyticAt_const.mul (delta_analytic f g a d z)) (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hdel)

end ABCFormal.ProfileEndpoint
