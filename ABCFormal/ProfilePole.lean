import ABCFormal.PoschlSelection
import ABCFormal.PathwiseUniform
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! A general fixed-width free well behind an arbitrary real transfer matrix.
The proof selects the first simple outgoing zero and recovers its exponentially
small imaginary part by comparing it with its complex conjugate. No estimate
of the imaginary part, resonance lifetime or pole displacement is an input. -/
noncomputable section
namespace ABCFormal.ProfilePole
open Complex Metric Set Filter
open scoped Topology ComplexConjugate

/-- Transfer entries are parametrized by exterior momentum (energy is its square). -/
structure Entries where
  A : ℝ → ℂ → ℂ
  B : ℝ → ℂ → ℂ
  C : ℝ → ℂ → ℂ
  D : ℝ → ℂ → ℂ

def wellV (a : ℝ) (p : ℂ) := sin (p * (a : ℂ))
def wellD (a : ℝ) (p : ℂ) := p * cos (p * (a : ℂ))

def value (T : Entries) (a q : ℝ) (p : ℂ) := T.A q p * wellV a p + T.B q p * wellD a p
def slope (T : Entries) (a q : ℝ) (p : ℂ) := T.C q p * wellV a p + T.D q p * wellD a p
def wall (T : Entries) (a q : ℝ) (p : ℂ) := slope T a q p - I*p*value T a q p

/-- Actual real-potential transfer identities, before choosing any pole. -/
structure RealTransfer (T : Entries) : Prop where
  det : ∀ q p, T.A q p * T.D q p - T.B q p * T.C q p = 1
  realA : ∀ q p, T.A q (conj p) = conj (T.A q p)
  realB : ∀ q p, T.B q (conj p) = conj (T.B q p)
  realC : ∀ q p, T.C q (conj p) = conj (T.C q p)
  realD : ∀ q p, T.D q (conj p) = conj (T.D q p)

def PathLimit (J : Set ℂ) (K : ℝ → ℝ) (X : ℝ → ℂ → ℂ) (v : ℂ) : Prop :=
  ∀ p ∈ J, ∀ P : ℝ → ℂ, Tendsto P atTop (𝓝 p) →
    Tendsto (fun q => X q (P q)/(K q : ℂ)) atTop (𝓝 v)

structure AsymptoticTransfer (T : Entries) (J : Set ℂ) (K : ℝ → ℝ) : Prop where
  smallA : PathLimit J K T.A 0
  smallB : PathLimit J K T.B 0
  largeC : PathLimit J K T.C 1
  smallD : PathLimit J K T.D 0

def normalizedWall (T : Entries) (K : ℝ → ℝ) (a q : ℝ) (p : ℂ) :=
  wall T a q p / (K q : ℂ)

theorem normalizedWall_uniform {T : Entries} {J : Set ℂ} {K : ℝ → ℝ}
    (hJ : IsOpen J) (h : AsymptoticTransfer T J K) (a : ℝ) :
    TendstoLocallyUniformlyOn (normalizedWall T K a) (wellV a) atTop J := by
  apply ABCFormal.pathwise_locallyUniform' hJ
  intro p hp P hP
  have hu := (continuous_sin.tendsto _).comp (hP.mul_const (a:ℂ))
  have hv := hP.mul ((continuous_cos.tendsto _).comp (hP.mul_const (a:ℂ)))
  have hx := ((h.smallA p hp P hP).mul hu).add ((h.smallB p hp P hP).mul hv)
  have hy := ((h.largeC p hp P hP).mul hu).add ((h.smallD p hp P hP).mul hv)
  have hh := hy.sub ((hP.const_mul I).mul hx)
  simp only [zero_mul, one_mul, add_zero, mul_zero, sub_zero] at hh
  apply hh.congr' (Eventually.of_forall (fun q => ?_))
  unfold normalizedWall wall slope value wellV wellD
  dsimp only [Function.comp_apply]
  ring

private theorem rootPhase {a : ℝ} (ha : 0<a) : ((Real.pi/a : ℝ):ℂ)*(a:ℂ)=(Real.pi:ℂ) := by
  exact_mod_cast div_mul_cancel₀ Real.pi ha.ne'

theorem select_first {T : Entries} {J : Set ℂ} {K : ℝ → ℝ} {a : ℝ} (ha : 0<a)
    (hJ : IsOpen J) (hj : ((Real.pi/a:ℝ):ℂ)∈J)
    (h : AsymptoticTransfer T J K)
    (holo : ∀ᶠ q in atTop, DifferentiableOn ℂ (normalizedWall T K a q) J) :
    ∃ r : ℝ, 0<r ∧ closedBall ((Real.pi/a:ℝ):ℂ) r ⊆ J ∧
    ∃ P : ℝ → ℂ, Tendsto P atTop (𝓝 ((Real.pi/a:ℝ):ℂ)) ∧
      ∀ᶠ q in atTop, P q ∈ closedBall ((Real.pi/a:ℝ):ℂ) r ∧
        normalizedWall T K a q (P q)=0 ∧ deriv (normalizedWall T K a q) (P q)≠0 ∧
        ∀ w∈closedBall ((Real.pi/a:ℝ):ℂ) r, normalizedWall T K a q w=0 → w=P q := by
  apply ABCFormal.PoschlSeries.select_simple_of_locally_uniform hJ hj
    (normalizedWall_uniform hJ h a) holo
  · rw [wellV,rootPhase ha,Complex.sin_pi]
  · have hd := ((hasDerivAt_id ((Real.pi/a:ℝ):ℂ)).mul_const (a:ℂ)).csin
    have hv : HasDerivAt (wellV a) (-(a:ℂ)) ((Real.pi/a:ℝ):ℂ) := by
      change HasDerivAt (fun z : ℂ => sin (z * (a : ℂ))) _ _
      simpa only [id_eq,one_mul,rootPhase ha, Complex.cos_pi,neg_one_mul] using! hd
    rw [hv.deriv]
    exact neg_ne_zero.mpr (ofReal_ne_zero.mpr ha.ne')

/-- At any outgoing zero the transmitted amplitude is fixed by unimodularity.
This equation keeps the exponentially small amplitude in relative scale. -/
theorem amplitude_identity {T : Entries} (hT : RealTransfer T) {a q : ℝ} {p : ℂ}
    (hz : wall T a q p=0) :
    (I*p*T.A q p-T.C q p)*value T a q p = wellD a p := by
  unfold wall slope value at hz
  unfold value
  linear_combination (norm := ring) -(T.A q p)*hz + (wellD a p)*(hT.det q p)

private theorem conjugate_data {T : Entries} (hT : RealTransfer T) (a q : ℝ) (p : ℂ) :
    value T a q (conj p)=conj (value T a q p) ∧
    slope T a q (conj p)=conj (slope T a q p) := by
  simp [value,slope,wellV,wellD,hT.realA,hT.realB,hT.realC,hT.realD,
    ← Complex.sin_conj, ← Complex.cos_conj]

theorem reflected_identity {T : Entries} (hT : RealTransfer T) {a q : ℝ} {p : ℂ}
    (hz : wall T a q p=0) :
    wall T a q (conj p) = -2*I*(conj p)*(conj (value T a q p)) := by
  have h := congrArg (conj : ℂ → ℂ) (sub_eq_zero.mp hz)
  rw [map_mul, map_mul, Complex.conj_I] at h
  rw [wall, (conjugate_data hT a q p).1, (conjugate_data hT a q p).2,h]
  ring

/-- A moving divided difference of holomorphic functions tends to the derivative
of their locally uniform limit, even if its endpoints approach exponentially
faster than the rate of approximation of those functions. -/
theorem secant_limit {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ} {J : Set ℂ} {p c : ℂ}
    (hJ : IsOpen J) (hp : p∈J) (hf : TendstoLocallyUniformlyOn F f atTop J)
    (holo : ∀ᶠ q in atTop, DifferentiableOn ℂ (F q) J)
    (hd : HasDerivAt f c p) {P Q : ℝ → ℂ} (hP : Tendsto P atTop (𝓝 p))
    (hQ : Tendsto Q atTop (𝓝 p)) (hneq : ∀ᶠ q in atTop, Q q≠P q) :
    Tendsto (fun q => (F q (Q q)-F q (P q))/(Q q-P q)) atTop (𝓝 c) := by
  have hdf := hf.deriv holo hJ
  have hcont := ((hf.differentiableOn holo hJ).analyticAt (hJ.mem_nhds hp)).deriv.continuousAt
  have hj : Tendsto (fun t : ℝ × ℂ => deriv (F t.1) t.2) (atTop ×ˢ 𝓝 p) (𝓝 c) := by
    apply ABCFormal.pathwise_joint_limit (F:=fun q z => deriv (F q) z)
    intro W hW
    rw [← hd.deriv]
    apply hdf.tendsto_comp hcont.continuousWithinAt hp
    rwa [hJ.nhdsWithin_eq hp]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have H := Metric.tendsto_nhds.mp hj (ε/2) (half_pos he)
  obtain ⟨S,hS,B,hB,hSB⟩ := mem_prod_iff.mp H
  obtain ⟨r,hr,hB'⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hB (hJ.mem_nhds hp))
  have hm := closedBall_mem_nhds p hr
  filter_upwards [hP.eventually hm,hQ.eventually hm,hS,hneq,holo] with q hPq hQq hSq hn hh
  have hδ : 0<‖Q q-P q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let G := fun z : ℂ => F q z - c*z
  have hdG (z : ℂ) (hz : z∈closedBall p r) : HasDerivAt G (deriv (F q) z-c) z := by
    simpa [G, Pi.sub_def] using! (hh.differentiableAt (hJ.mem_nhds (hB' hz).2)).hasDerivAt.sub
      ((hasDerivAt_id z).const_mul c)
  have hnorm (z : ℂ) (hz : z∈closedBall p r) : ‖deriv (F q) z-c‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    exact (show dist (deriv (F q) z) c < ε/2 from hSB (a:=(q,z)) ⟨hSq,(hB' hz).1⟩).le
  have hi := (convex_closedBall p r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hdG z hz).hasDerivWithinAt) hnorm hPq hQq
  rw [dist_eq_norm,show (F q (Q q)-F q (P q))/(Q q-P q)-c =
    (G (Q q)-G (P q))/(Q q-P q) by dsimp [G]; field_simp [sub_ne_zero.mpr hn]; ring,
    norm_div,div_lt_iff₀ hδ]
  exact hi.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hδ)

/-- Quantitative Siegert width at the selected first outgoing zero. The input
is transfer convergence on a fixed neighborhood; all calculations at the
exponentially smaller width scale follow from the transfer identities. -/
theorem width_limit {T : Entries} {J : Set ℂ} {K : ℝ → ℝ} {a : ℝ} (ha : 0<a)
    (hJ : IsOpen J) (hj : ((Real.pi/a:ℝ):ℂ)∈J) (hT : RealTransfer T)
    (hK : ∀ᶠ q in atTop, K q≠0) (h : AsymptoticTransfer T J K)
    (holo : ∀ᶠ q in atTop, DifferentiableOn ℂ (normalizedWall T K a q) J)
    {P : ℝ → ℂ} (hP : Tendsto P atTop (𝓝 ((Real.pi/a:ℝ):ℂ)))
    (hz : ∀ᶠ q in atTop, wall T a q (P q)=0) :
    Tendsto (fun q => K q^2 * (-2*((P q)^2).im)) atTop (𝓝 (4*(Real.pi/a)^3/a)) := by
  let p : ℝ := Real.pi/a
  have hp : 0<p := div_pos Real.pi_pos ha
  have hap : (p:ℂ)*(a:ℂ)=(Real.pi:ℂ) := rootPhase ha
  have hac : (a:ℂ)≠0 := ofReal_ne_zero.mpr ha.ne'
  have hpc : (p:ℂ)≠0 := ofReal_ne_zero.mpr hp.ne'
  let Q := fun q => conj (P q)
  have hQ : Tendsto Q atTop (𝓝 (p:ℂ)) := by
    simpa only [Q, p, Function.comp_def, Complex.conj_ofReal] using! (continuous_conj.tendsto _).comp hP
  have hb := ((hP.const_mul I).mul (h.smallA _ hj P hP)).sub (h.largeC _ hj P hP)
  simp only [mul_zero, zero_sub] at hb
  have hd0 := hP.mul ((continuous_cos.tendsto _).comp (hP.mul_const (a:ℂ)))
  change Tendsto (fun q => wellD a (P q)) atTop (𝓝 ((p:ℂ)*cos ((p:ℂ)*a))) at hd0
  rw [hap, Complex.cos_pi, mul_neg_one] at hd0
  have hY : Tendsto (fun q => (K q:ℂ)*value T a q (P q)) atTop (𝓝 (p:ℂ)) := by
    have hn := hd0.div hb (neg_ne_zero.mpr one_ne_zero)
    simp only [neg_div_neg_eq,div_one] at hn
    apply hn.congr'
    filter_upwards [hK,hz,hb.eventually_ne (neg_ne_zero.mpr one_ne_zero)] with q hk hzq hneq
    have hkc := ofReal_ne_zero.mpr hk
    apply (div_eq_iff hneq).mpr
    have hid := amplitude_identity hT hzq
    calc
      wellD a (P q) = (I*P q*T.A q (P q)-T.C q (P q))*value T a q (P q) := hid.symm
      _ = (K q:ℂ)*value T a q (P q)*(I*P q*(T.A q (P q)/K q) - T.C q (P q)/K q) := by
        field_simp [hkc]
  have href := hz.mono fun q hq => reflected_identity hT hq
  have hneq : ∀ᶠ q in atTop, Q q≠P q := by
    filter_upwards [hY.eventually_ne hpc,hP.eventually_ne hpc,hz,href] with q hYq hpq hzq hrq
    intro heq
    change conj (P q)=P q at heq
    rw [heq,hzq] at hrq
    have hyq := (mul_ne_zero_iff.mp hYq).2
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hpq)
      ((map_ne_zero (conj : ℂ →+* ℂ)).mpr hyq)) hrq.symm
  have hd : HasDerivAt (wellV a) (-(a:ℂ)) (p:ℂ) := by
    change HasDerivAt (fun z : ℂ => sin (z * (a : ℂ))) _ _
    simpa only [id_eq,one_mul,hap,Complex.cos_pi,neg_one_mul] using!
      ((hasDerivAt_id (p:ℂ)).mul_const (a:ℂ)).csin
  let S := fun q => (normalizedWall T K a q (Q q) - normalizedWall T K a q (P q))/(Q q-P q)
  have hs : Tendsto S atTop (𝓝 (-(a:ℂ))) :=
    secant_limit hJ hj (normalizedWall_uniform hJ h a) holo hd hP hQ hneq
  have hY' := (continuous_conj.tendsto _).comp hY
  change Tendsto (fun q => conj ((K q:ℂ)*value T a q (P q))) atTop (𝓝 (conj (p:ℂ))) at hY'
  simp only [map_mul,Complex.conj_ofReal] at hY'
  have hprod := (((hQ.const_mul (-2*I)).mul hY').div hs (neg_ne_zero.mpr hac))
  have hdisp : Tendsto (fun q => (K q:ℂ)^2*(Q q-P q)) atTop
      (𝓝 (2*I*(p:ℂ)^2/(a:ℂ))) := by
    convert hprod.congr' (f₂:=fun q => (K q:ℂ)^2*(Q q-P q)) ?_ using 1
    · congr 1
      ring
    · filter_upwards [href,hz,hK,hneq,hs.eventually_ne (neg_ne_zero.mpr hac)] with q hrefq hzq hk hn hsn
      apply (div_eq_iff hsn).mpr
      dsimp [S,normalizedWall,Q]
      change conj (P q)≠P q at hn
      rw [hrefq,hzq,zero_div,sub_zero]
      field_simp [ofReal_ne_zero.mpr hk,sub_ne_zero.mpr hn]
  have hi := (continuous_im.tendsto _).comp hdisp
  change Tendsto (fun q => (((K q:ℂ)^2)*(conj (P q)-P q)).im) atTop
    (𝓝 ((2*I*(p:ℂ)^2/(a:ℂ)).im)) at hi
  have hconst : (2*I*(p:ℂ)^2/(a:ℂ)).im = 2*p^2/a := by
    rw [← Complex.ofReal_pow,show (2:ℂ)*I*(↑(p^2):ℂ)/(a:ℂ)=I*((2*p^2/a:ℝ):ℂ) by push_cast; ring,
      Complex.I_mul_im, Complex.ofReal_re]
  rw [hconst] at hi
  simp only [← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero, Complex.sub_im, Complex.conj_im] at hi
  have hre : Tendsto (fun q => (P q).re) atTop (𝓝 p) := (continuous_re.tendsto _).comp hP
  convert (hi.mul (hre.const_mul 2)).congr' (f₂:=fun q => K q^2 * (-2*((P q)^2).im)) ?_ using 1
  · congr 1
    dsimp [p]
    ring
  · filter_upwards with q
    simp only [pow_two,Complex.mul_im]
    ring

/-- Cauchy slope at the wall of the Jost solution launched at the right
interface with value one and outgoing slope i p. -/
def spatialSlope (T : Entries) (a q : ℝ) (p : ℂ) : ℂ :=
  p * wellV a p * (T.D q p-I*p*T.B q p) +
  cos (p*(a:ℂ))*(I*p*T.A q p-T.C q p)

/-- The denominator for Dirichlet slope one instead of sine amplitude one.
All uses are near the nonzero first momentum. -/
def regularWall (T : Entries) (a q : ℝ) (p : ℂ) : ℂ := wall T a q p/p

theorem spatialSlope_limit {T : Entries} {J : Set ℂ} {K : ℝ → ℝ} {a : ℝ}
    (ha : 0<a) (hj : ((Real.pi/a:ℝ):ℂ)∈J) (h : AsymptoticTransfer T J K)
    {P : ℝ → ℂ} (hP : Tendsto P atTop (𝓝 ((Real.pi/a:ℝ):ℂ))) :
    Tendsto (fun q => spatialSlope T a q (P q)/(K q:ℂ)) atTop (𝓝 1) := by
  have hu := (continuous_sin.tendsto _).comp (hP.mul_const (a:ℂ))
  have hv := (continuous_cos.tendsto _).comp (hP.mul_const (a:ℂ))
  change Tendsto _ _ (𝓝 (sin (((Real.pi/a:ℝ):ℂ)*a))) at hu
  change Tendsto _ _ (𝓝 (cos (((Real.pi/a:ℝ):ℂ)*a))) at hv
  rw [rootPhase ha,Complex.sin_pi] at hu
  rw [rootPhase ha,Complex.cos_pi] at hv
  have hh := ((hP.mul hu).mul ((h.smallD _ hj P hP).sub
    ((hP.const_mul I).mul (h.smallB _ hj P hP)))).add
    (hv.mul (((hP.const_mul I).mul (h.smallA _ hj P hP)).sub (h.largeC _ hj P hP)))
  simp only [mul_zero,sub_zero,zero_sub,neg_mul_neg,one_mul,zero_add] at hh
  apply hh.congr' (Eventually.of_forall (fun q => ?_))
  dsimp [spatialSlope,wellV]
  ring

theorem regular_deriv_limit {T : Entries} {J : Set ℂ} {K : ℝ → ℝ} {a : ℝ} (ha : 0<a)
    (hJ : IsOpen J) (hj : ((Real.pi/a:ℝ):ℂ)∈J) (hK : ∀ᶠ q in atTop, K q≠0)
    (h : AsymptoticTransfer T J K)
    (holo : ∀ᶠ q in atTop, DifferentiableOn ℂ (normalizedWall T K a q) J)
    {P : ℝ → ℂ} (hP : Tendsto P atTop (𝓝 ((Real.pi/a:ℝ):ℂ)))
    (hz : ∀ᶠ q in atTop, normalizedWall T K a q (P q)=0) :
    Tendsto (fun q => deriv (regularWall T a q) (P q)/(K q:ℂ)) atTop
      (𝓝 (-(a:ℂ)/((Real.pi/a:ℝ):ℂ))) := by
  let p := Real.pi/a
  have hp : 0<p := div_pos Real.pi_pos ha
  have hpc : (p:ℂ)≠0 := ofReal_ne_zero.mpr hp.ne'
  have hd : HasDerivAt (wellV a) (-(a:ℂ)) (p:ℂ) := by
    change HasDerivAt (fun z : ℂ => sin (z * (a : ℂ))) _ _
    simpa only [p,id_eq,one_mul,rootPhase ha,Complex.cos_pi,neg_one_mul] using!
      ((hasDerivAt_id (p:ℂ)).mul_const (a:ℂ)).csin
  have hder := (normalizedWall_uniform hJ h a).deriv holo hJ
  have hc := (((normalizedWall_uniform hJ h a).differentiableOn holo hJ).analyticAt
    (hJ.mem_nhds hj)).deriv.continuousAt
  have hW := hder.tendsto_comp hc.continuousWithinAt hj (by rwa [hJ.nhdsWithin_eq hj] : Tendsto P atTop (𝓝[J] (p:ℂ)))
  rw [hd.deriv] at hW
  apply (hW.div hP hpc).congr'
  filter_upwards [holo,hP.eventually (hJ.mem_nhds hj),hz,hK,hP.eventually_ne hpc] with q H hjq hzq hk hpq
  have hqc := ofReal_ne_zero.mpr hk
  have hh := (H.differentiableAt (hJ.mem_nhds hjq)).hasDerivAt
  have eq : regularWall T a q = fun w => (normalizedWall T K a q w * (K q:ℂ))/w := by
    funext w
    simp [regularWall,normalizedWall,hqc]
  have hy := ((hh.mul_const (K q:ℂ)).fun_div (hasDerivAt_id _) hpq).deriv
  simp only [id_eq] at hy
  rw [eq,hy,hzq]
  dsimp only [Function.comp_apply,Pi.div_apply,id_eq]
  field_simp [hqc,hpq]; ring

/-- The family of physical outgoing zeros, selected without assuming any
information on the location, width, or residue of a moving pole. -/
theorem physical_first_pole {T : Entries} {J : Set ℂ} {K : ℝ → ℝ} {a : ℝ} (ha : 0<a)
    (hJ : IsOpen J) (hj : ((Real.pi/a:ℝ):ℂ)∈J) (hT : RealTransfer T)
    (hK : Tendsto K atTop atTop) (h : AsymptoticTransfer T J K)
    (holo : ∀ᶠ q in atTop, DifferentiableOn ℂ (normalizedWall T K a q) J) :
    ∃ r : ℝ, 0<r ∧ closedBall ((Real.pi/a:ℝ):ℂ) r ⊆ J ∧
    ∃ P : ℝ → ℂ, Tendsto P atTop (𝓝 ((Real.pi/a:ℝ):ℂ)) ∧
      (∀ᶠ q in atTop, P q ∈ closedBall ((Real.pi/a:ℝ):ℂ) r ∧
        (P q).re>0 ∧ (P q).im<0 ∧
        regularWall T a q (P q)=0 ∧ deriv (regularWall T a q) (P q)≠0 ∧
        ∀ w∈closedBall ((Real.pi/a:ℝ):ℂ) r, w≠0 → regularWall T a q w=0 → w=P q) ∧
      Tendsto (fun q => K q^2 * (-2*((P q)^2).im)) atTop (𝓝 (4*(Real.pi/a)^3/a)) ∧
      Tendsto (fun q => deriv (regularWall T a q) (P q)/(K q:ℂ)) atTop
        (𝓝 (-(a:ℂ)/((Real.pi/a:ℝ):ℂ))) ∧
      Tendsto (fun q => spatialSlope T a q (P q)/(K q:ℂ)) atTop (𝓝 1) := by
  obtain ⟨r,hr,hin,P,hP,hpoles⟩ := select_first ha hJ hj h holo
  have hk := (hK.eventually_gt_atTop 0).mono (fun q hq => hq.ne')
  have h0 := hpoles.mono fun q hq => hq.2.1
  have hz : ∀ᶠ q in atTop, wall T a q (P q)=0 := by
    filter_upwards [h0,hk] with q hq hKq
    exact (div_eq_zero_iff.mp hq).resolve_right (ofReal_ne_zero.mpr hKq)
  have hwidth := width_limit ha hJ hj hT hk h holo hP hz
  have hD := regular_deriv_limit ha hJ hj hk h holo hP h0
  have hnum : 0<Real.pi/a := div_pos Real.pi_pos ha
  have hpos : 0<4*(Real.pi/a)^3/a := by positivity
  have hne : -(a:ℂ)/((Real.pi/a:ℝ):ℂ)≠0 :=
    div_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr ha.ne')) (ofReal_ne_zero.mpr hnum.ne')
  have hre : Tendsto (fun q => (P q).re) atTop (𝓝 (Real.pi/a)) :=
    (continuous_re.tendsto _).comp hP
  refine ⟨r,hr,hin,P,hP,?_,hwidth,hD,spatialSlope_limit ha hj h hP⟩
  filter_upwards [hpoles,hz,hD.eventually_ne hne,hwidth.eventually (Ioi_mem_nhds hpos),
    hre.eventually (Ioi_mem_nhds hnum)] with q hpq hzq hDq hwq hrq
  have him : (P q).im<0 := by
    have hsg := pos_of_mul_pos_right (show 0<K q^2 * (-2*((P q)^2).im) from hwq) (sq_nonneg _)
    simp only [pow_two,Complex.mul_im] at hsg
    by_contra! hpim
    nlinarith [mul_nonneg (show 0≤(P q).re from hrq.le) hpim]
  refine ⟨hpq.1,hrq,him,by simp [regularWall,hzq],(div_ne_zero_iff.mp hDq).1,?_⟩
  intro w hw hne hreg
  apply hpq.2.2.2 w hw
  simp [normalizedWall,(div_eq_zero_iff.mp hreg).resolve_right hne]

end ABCFormal.ProfilePole
