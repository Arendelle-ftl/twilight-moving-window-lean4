import ABCFormal.MovingBottomSlab
import ABCFormal.CapSpectrumIdentity
import Twilight.SineHilbert
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic
import ABCFormal.MovingUnitaryPhysical
import ABCFormal.MovingStrip
import ABCFormal.MovingWindowEstimate
import ABCFormal.MovingBottomResult
import ABCFormal.MovingWindowScale
import ABCFormal.MovingVertical
import ABCFormal.MovingWindowSup
import ABCFormal.MovingProbabilityPrepared
import Mathlib.Analysis.Normed.Group.Tannery
import ABCFormal.ProfileCapExact

/-! # Degenerate and thermal Fermi gases in a half-line well

A physical level is indexed by a natural number one less than its box mode
number. All barrier-height limits use fixed occupation weights. -/

/-! ## Dirichlet orbitals and energy sources -/
noncomputable section
namespace ABCFormal.FermiGas
open Set Filter Complex MeasureTheory ProfileBox ProfileEndpoint Square
open scoped Topology Interval

def modeFreq (a : ℝ) (k : ℕ) : ℝ := ((k:ℝ)+1)*freq a

def boxMode (a : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2/a)*Real.sin (modeFreq a k*x)

def modeSource (a : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in (0:ℝ)..a, well 0 x z*(boxMode a k x:ℂ)

/-- Signed ratio of the endpoint amplitudes. -/
def modeWeight (k : ℕ) : ℝ := (-1:ℝ)^k/((k:ℝ)+1)

theorem modeFreq_pos {a : ℝ} (ha : 0<a) (k : ℕ) : 0<modeFreq a k := by
  exact mul_pos (by positivity) (freq_pos ha)

theorem boxMode_cont (a : ℝ) (k : ℕ) : Continuous (boxMode a k) := by
  unfold boxMode
  fun_prop

@[simp] theorem boxMode_ground (a x : ℝ) : boxMode a 0 x=box a x := by
  simp [boxMode,modeFreq,box]

@[simp] theorem modeSource_ground (a : ℝ) (z : ℂ) :
    modeSource a 0 z=projection a z := by
  simp [modeSource,projection]

theorem modeFreq_mul {a : ℝ} (ha : 0<a) (k : ℕ) :
    modeFreq a k*a=Twilight.modeFrequency k := by
  simp [modeFreq,Twilight.modeFrequency,mul_assoc,freq_mul ha]

theorem boxMode_right {a : ℝ} (ha : 0<a) (k : ℕ) : boxMode a k a=0 := by
  simp [boxMode,modeFreq_mul ha,Twilight.modeFrequency_sin_zero]

theorem modeSource_analytic {a : ℝ} (k : ℕ) (ha : 0≤a) (z : ℂ) :
    AnalyticAt ℂ (modeSource a k) z :=
  well_projection_analytic ha (boxMode a k) (boxMode_cont a k) z

/-- The denominator-cleared Wronskian identity, including both removable
singularities. Derivation in the spatial variable avoids a choice of root. -/
theorem modeSource_wronskian {a : ℝ} (ha : 0<a) (k : ℕ) (z : ℂ) :
    ((modeFreq a k:ℂ)^2-z)*modeSource a k z =
      (-1:ℂ)^k*(modeFreq a k:ℂ)*(Real.sqrt (2/a):ℂ)*well 0 a z := by
  let K : ℂ := modeFreq a k
  let A : ℂ := Real.sqrt (2/a)
  let w := fun y : ℝ => wellD 0 y z*sin (K*y)-K*well 0 y z*cos (K*y)
  have hd (x : ℝ) : HasDerivAt w
      ((K^2-z)*(well 0 x z*sin (K*x))) x := by
    obtain ⟨h,h'⟩ := (CapWave.rectangular_regular_ode 0 0 z x).1
    have hsin := (((hasDerivAt_id (x:ℂ)).const_mul K).csin).comp_ofReal
    have hcos := (((hasDerivAt_id (x:ℂ)).const_mul K).ccos).comp_ofReal
    apply ((h'.fun_mul hsin).fun_sub ((h.const_mul K).fun_mul hcos)).congr_deriv
    simp only [Complex.ofReal_zero,zero_pow (by decide : (2:ℕ)≠0),zero_sub,id_eq,mul_one]
    ring
  have hc : Continuous (fun x : ℝ => (K^2-z)*(well 0 x z*sin (K*x))) :=
    continuous_const.mul (((CapWave.well_joint 0).1.comp (continuous_const.prodMk continuous_id)).mul
      (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=a)
    (fun x _ => hd x) (hc.intervalIntegrable 0 a)
  have hka : K*(a:ℂ)=(Twilight.modeFrequency k:ℂ) := by
    dsimp [K]
    exact_mod_cast modeFreq_mul ha k
  have hca : cos (Twilight.modeFrequency k:ℂ)=(-1:ℂ)^(k+1) := by
    rw [← Complex.ofReal_cos]
    have h := Real.cos_nat_mul_pi_sub 0 (k+1)
    simp only [sub_zero,Real.cos_zero,mul_one] at h
    exact_mod_cast h
  have hzero : well 0 0 z=0 := by
    rw [well,Twilight.energyBarrierSine_eq _ (Twilight.energySqrt_sq _)]
    simp [Twilight.sinhOverK]
  simp only [w,Complex.ofReal_zero,mul_zero,Complex.sin_zero,Complex.cos_zero,mul_one,
    hzero,sub_zero,hka,Twilight.modeFrequency_complex_sin_zero,hca,zero_sub,
    intervalIntegral.integral_const_mul] at hi
  have hfun (x : ℝ) : well 0 x z*(boxMode a k x:ℂ)=A*(well 0 x z*sin (K*x)) := by
    simp only [boxMode,A,K,ofReal_mul,ofReal_sin]
    ring
  unfold modeSource
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul]
  change (K^2-z)*(A*_)=(-1:ℂ)^k*K*A*well 0 a z
  rw [mul_left_comm,hi,pow_succ]
  ring

/-- Express all threshold transforms in terms of the first, with the pole
at the individual orbital energy still cleared. -/
theorem modeSource_relative {a : ℝ} (ha : 0<a) (k : ℕ) (z : ℂ) :
    ((modeFreq a k:ℂ)^2-z)*modeSource a k z =
    (-1:ℂ)^k*((k:ℂ)+1)*(((freq a:ℂ)^2-z)*projection a z) := by
  have hg := modeSource_wronskian ha 0 z
  simp only [modeFreq,Nat.cast_zero,zero_add,one_mul,pow_zero,modeSource_ground] at hg
  rw [modeSource_wronskian ha,hg]
  simp only [modeFreq,ofReal_mul,ofReal_add,ofReal_natCast,ofReal_one]
  ring

/-- The exact mode ratio in energy coordinates. -/
theorem modeSource_ratio {a : ℝ} (ha : 0<a) (k : ℕ) {z : ℂ}
    (hz : (modeFreq a k:ℂ)^2-z≠0) :
    modeSource a k z = (modeWeight k:ℂ)*projection a z *
      ((1-z/(freq a:ℂ)^2)/(1-z/(modeFreq a k:ℂ)^2)) := by
  let m : ℂ := (k:ℂ)+1
  let f : ℂ := freq a
  have hm : m≠0 := by dsimp [m]; exact_mod_cast (show (k:ℝ)+1≠0 by positivity)
  have hf : f≠0 := Complex.ofReal_ne_zero.mpr (freq_pos ha).ne'
  have he : (modeFreq a k:ℂ)=m*f := by simp [modeFreq,m,f]
  rw [he] at hz ⊢
  have h := modeSource_relative ha k z
  rw [he] at h
  change ((m*f)^2-z)*modeSource a k z=(-1:ℂ)^k*m*((f^2-z)*projection a z) at h
  have hden : 1-z/(m*f)^2=((m*f)^2-z)/(m*f)^2 := by
    field_simp [hm,hf]
  rw [hden]
  have hw : (modeWeight k:ℂ)=(-1:ℂ)^k/m := by simp [modeWeight,m]
  rw [hw]
  change modeSource a k z = (-1:ℂ)^k/m * projection a z *
    ((1-z/f^2)/(((m*f)^2-z)/(m*f)^2))
  calc
    _ = ((-1:ℂ)^k*m*((f^2-z)*projection a z))/((m*f)^2-z) := by
      apply (eq_div_iff hz).mpr
      simpa [mul_comm] using h
    _ = _ := by field_simp [hm,hf,hz]

theorem modeSource_zero {a : ℝ} (ha : 0<a) (k : ℕ) :
    modeSource a k 0 = (modeWeight k:ℂ)*projection a 0 := by
  have hn := Complex.ofReal_ne_zero.mpr (modeFreq_pos ha k).ne'
  simpa using modeSource_ratio ha k (z:=0) (by simpa using pow_ne_zero 2 hn)

/-- The complex-momentum bound required by the individual source contour. -/
theorem modeSource_high {a : ℝ} (k : ℕ) (ha : 0<a) :
    ∃ P C : ℝ, 0≤C ∧ ∀ p : ℂ, P≤‖p‖ → |p.im|≤1 →
      ‖p‖^3*‖modeSource a k (p^2)‖≤C := by
  let r := modeFreq a k
  let A := Real.sqrt (2/a)
  let L := Real.exp |a|
  have hr : 0<r := modeFreq_pos ha k
  have hA : 0<A := Real.sqrt_pos.mpr (by positivity)
  have hL : 0<L := Real.exp_pos _
  refine ⟨2*(r+1),2*r*A*L,by positivity,?_⟩
  intro p hp hpi
  have hp' : 0<‖p‖ := by linarith
  have hmode : ‖p‖*‖mode p a‖ ≤ L := by
    rw [mode_eq (norm_pos_iff.mp hp'),norm_div,←mul_div_assoc,mul_div_cancel_left₀ _ hp'.ne']
    apply (Twilight.norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul]
    simpa using mul_le_mul_of_nonneg_right hpi (abs_nonneg a)
  have h2 : ‖p‖^2/2≤‖(r:ℂ)^2-p^2‖ := by
    have ht := norm_sub_norm_le (p^2) ((r:ℂ)^2)
    rw [norm_sub_rev,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
    nlinarith [mul_nonneg (by linarith : 0≤‖p‖-2*r) (by linarith : 0≤‖p‖+2*r)]
  have hJ := congrArg norm (modeSource_wronskian ha k (p^2))
  rw [mode_energy] at hJ
  change ‖((r:ℂ)^2-p^2)*modeSource a k (p^2)‖ =
    ‖(-1:ℂ)^k*(r:ℂ)*(A:ℂ)*mode p a‖ at hJ
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hA] at hJ
  have h := mul_le_mul_of_nonneg_right h2 (norm_nonneg (modeSource a k (p^2)))
  rw [hJ] at h
  nlinarith only [mul_le_mul_of_nonneg_left h hp'.le,
    mul_le_mul_of_nonneg_left hmode (mul_pos hr hA).le]

theorem modeSource_zero_ne {a : ℝ} (ha : 0<a) (k : ℕ) : modeSource a k 0≠0 := by
  rw [modeSource_zero ha]
  apply mul_ne_zero
  · apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  · have h := projection_sq a (0:ℂ)
    simp only [zero_pow (by decide : (2:ℕ)≠0)] at h
    rw [h]
    intro H
    simpa [H] using overlap_zero_pos ha

theorem modeSource_zero_norm_le {a : ℝ} (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, ‖modeSource a k 0‖≤C := by
  refine ⟨‖projection a 0‖+1,by positivity,?_⟩
  intro k
  rw [modeSource_zero ha,norm_mul]
  have h : ‖(modeWeight k:ℂ)‖ ≤ 1 := by
    simp only [Complex.norm_real,Real.norm_eq_abs,modeWeight,abs_div,abs_pow,abs_neg,
      abs_one,one_pow,abs_of_pos (show 0<(k:ℝ)+1 by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (projection a 0))]

def unitSource (a : ℝ) (k : ℕ) (z : ℂ) := modeSource a k z/modeSource a k 0

private theorem unitSource_cleared {a : ℝ} (ha : 0<a) (k : ℕ) (z : ℂ) :
    (1-z/(modeFreq a k:ℂ)^2)*unitSource a k z=well 0 a z/(a:ℂ) := by
  let r : ℂ := modeFreq a k
  let c : ℂ := (-1:ℂ)^k*r*(Real.sqrt (2/a):ℂ)
  have hr : r≠0 := Complex.ofReal_ne_zero.mpr (modeFreq_pos ha k).ne'
  have hc : c≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hr)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hj : (r^2-z)*modeSource a k z=c*well 0 a z := modeSource_wronskian ha k z
  have h0 : r^2*modeSource a k 0=c*(a:ℂ) := by
    simpa [r,c,well_zero,Square.h] using modeSource_wronskian ha k 0
  change (1-z/r^2)*(modeSource a k z/modeSource a k 0)=_
  calc
    _ = ((r^2-z)*modeSource a k z)/(r^2*modeSource a k 0) := by
      field_simp [hr,modeSource_zero_ne ha k]
    _ = _ := by
      rw [hj,h0]
      field_simp [hc,Complex.ofReal_ne_zero.mpr ha.ne']

/-- Uniform endpoint convergence, in selector form. The selector may vary
arbitrarily with the barrier height. -/
theorem unitSource_path {a : ℝ} (ha : 0<a) (N : ℝ→ℕ) {Z : ℝ→ℂ}
    (hZ : Tendsto Z atTop (𝓝 0)) :
    Tendsto (fun q => unitSource a (N q) (Z q)) atTop (𝓝 1) := by
  let d := fun q => Z q/(modeFreq a (N q):ℂ)^2
  have hf := freq_pos ha
  have hd : Tendsto d atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun q => ‖Z q‖/(freq a)^2)
    · filter_upwards with q
      dsimp [d]
      rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (modeFreq_pos ha _)]
      apply div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hf)
      apply pow_le_pow_left₀ hf.le
      show freq a ≤ ((N q:ℝ)+1)*freq a
      exact le_mul_of_one_le_left hf.le (by linarith [Nat.cast_nonneg (α:=ℝ) (N q)])
    · simpa using hZ.norm.div_const ((freq a)^2)
  have hden : Tendsto (fun q => 1-d q) atTop (𝓝 (1:ℂ)) := by
    simpa using (tendsto_const_nhds (x:=(1:ℂ))).sub hd
  have hw : Tendsto (fun q => well 0 a (Z q)/(a:ℂ)) atTop (𝓝 (1:ℂ)) := by
    simpa [Function.comp_def, well_zero,Square.h,ha.ne'] using!
      (((well_analytic 0 a 0).continuousAt.tendsto.comp hZ).div_const (a:ℂ))
  have hlim := hw.div hden one_ne_zero
  simp only [div_one] at hlim
  apply hlim.congr'
  filter_upwards [hden.eventually_ne one_ne_zero] with q hq
  exact ((eq_div_iff hq).mpr (by
    simpa only [mul_comm] using unitSource_cleared ha (N q) (Z q))).symm

/-- All box sources share one integrable energy majorant on the strip.
Its coefficient grows at most cubically in physical mode number. -/
theorem modeSource_strip_bound (B : ProfileModel.Barrier) :
    ∃ R C : ℝ, 1≤R ∧ 0<C ∧ ∀ (k : ℕ) (z : ℂ), 0≤z.re → |z.im|≤1 →
      ‖modeSource B.a k z‖ ≤ C*((k:ℝ)+1)^3*MovingBottom.majorant R z.re := by
  let a := B.a
  let f := freq a
  let A := Real.sqrt (2/a)
  have ha : 0<a := B.well_pos
  have hf : 0<f := freq_pos ha
  have hA : 0<A := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨R,T,hR,_,hT,H⟩ := MovingBottom.free_factors B 1
  let M := T*A*a
  let C := M + M*(2*f)^3 + 2*f*A*T + 1
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hM : 0<M := mul_pos (mul_pos hTp hA) ha
  have hlowC : 0≤M*(2*f)^3 := by positivity
  have hhiC : 0≤2*f*A*T := by positivity
  have hC : M≤C := by dsimp [C]; linarith
  have hC' : M*(2*f)^3≤C := by dsimp [C]; linarith
  have hC'' : 2*f*A*T≤C := by dsimp [C]; linarith
  refine ⟨R,C,hR,hM.trans_le hC,?_⟩
  intro k z hz hi
  let m : ℝ := (k:ℝ)+1
  let r := modeFreq a k
  have hm : 1≤m := by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hmp : 0<m := zero_lt_one.trans_le hm
  have hr : 0<r := modeFreq_pos ha k
  have hm3 : 1≤m^3 := by
    calc 1 = (1:ℝ)^3 := by norm_num
         _ ≤ m^3 := pow_le_pow_left₀ zero_le_one hm _
  have hbase : ‖modeSource a k z‖ ≤ M := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=T*A) ?_).trans_eq
    · simp [M,abs_of_pos ha]
    · intro x hx
      have hmem : x ∈ Icc (0:ℝ) a := Ioc_subset_Icc_self (by simpa [uIoc_of_le ha.le] using hx)
      have hb : ‖(boxMode a k x:ℂ)‖≤A := by
        change ‖((A*Real.sin (modeFreq a k*x):ℝ):ℂ)‖≤A
        rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hA]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) hA.le
      exact (norm_mul_le ..).trans (mul_le_mul (H z hz hi x hmem).2.1 hb
        (norm_nonneg _) hTp.le)
  change ‖modeSource a k z‖≤C*m^3*MovingBottom.majorant R z.re
  by_cases hsmall : z.re≤R
  · rw [MovingBottom.majorant,ite_eq_left hsmall,mul_one]
    exact hbase.trans (hC.trans (le_mul_of_one_le_right (hM.trans_le hC).le hm3))
  have hpos := zero_lt_one.trans_le (hR.trans (le_of_not_ge hsmall))
  have hs := Real.sqrt_nonneg z.re
  have hexp : (Real.sqrt z.re)^3=z.re^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hz]; congr 1; norm_num
  rw [MovingBottom.majorant,ite_eq_right hsmall,Real.rpow_neg hz,←div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mpr
  rw [←hexp]
  by_cases hlow : z.re ≤ 2*r^2
  · have hroot : Real.sqrt z.re≤2*r := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg r]⟩
    calc
      _ ≤ M*(2*r)^3 := mul_le_mul hbase (pow_le_pow_left₀ hs hroot _) (by positivity) hM.le
      _ = (M*(2*f)^3)*m^3 := by dsimp [r,modeFreq,m,f]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC' (by positivity)
  · have hden : z.re/2 ≤ ‖(r:ℂ)^2-z‖ := by
      have hx := Complex.abs_re_le_norm (((r^2:ℝ):ℂ)-z)
      simp only [Complex.sub_re,Complex.ofReal_re] at hx
      rw [←Complex.ofReal_pow]
      linarith [neg_le_abs (r^2-z.re),lt_of_not_ge hlow]
    have hq := congrArg norm (modeSource_wronskian ha k z)
    change ‖((r:ℂ)^2-z)*modeSource a k z‖=‖(-1:ℂ)^k*(r:ℂ)*(A:ℂ)*well 0 a z‖ at hq
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hA] at hq
    have hhalf := (mul_le_mul_of_nonneg_right hden (norm_nonneg (modeSource a k z))).trans_eq hq
    have hp : Real.sqrt z.re ≤ ‖rootEnergy z‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _,by
      rw [←norm_pow,show (rootEnergy z)^2=z from Twilight.energySqrt_sq z]
      exact Complex.re_le_norm z⟩
    have hprod := (H z hz hi a ⟨ha.le,le_rfl⟩).1
    rw [norm_mul] at hprod
    have hb := (mul_le_mul_of_nonneg_right hp (norm_nonneg (well 0 a z))).trans hprod
    have hs2 := Real.sq_sqrt hz
    have hmul := mul_le_mul_of_nonneg_right hhalf hs
    have hmode : ‖modeSource a k z‖*(Real.sqrt z.re)^3 ≤ 2*r*A*T := by
      calc _ = 2*((z.re/2*‖modeSource a k z‖)*Real.sqrt z.re) := by
                calc _ = 2*((((Real.sqrt z.re)^2)/2*‖modeSource a k z‖)*Real.sqrt z.re) := by ring
                     _ = _ := by rw [hs2]
           _ ≤ 2*(r*A*‖well 0 a z‖*Real.sqrt z.re) := by linarith only [hmul]
           _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hb (mul_pos hr hA).le]
    have hmle : m≤m^3 := by
      calc m = m*1 := (mul_one _).symm
           _ ≤ m*m^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hm) hmp.le
           _ = _ := by ring
    calc
      _ ≤ 2*r*A*T := hmode
      _ = (2*f*A*T)*m := by dsimp [r,modeFreq,m,f]; ring
      _ ≤ _ := mul_le_mul hC'' hmle hmp.le (hM.trans_le hC).le

end ABCFormal.FermiGas
end

/-! ## Occupation weights and infinite sums -/
noncomputable section

namespace ABCFormal.FermiGas

open Filter
open scoped Topology

/-- Physical mode number associated to a zero-based sequence index. -/
def level (k : ℕ) : ℝ := (k : ℝ) + 1

theorem level_ge_one (k : ℕ) : 1 ≤ level k := by
  dsimp [level]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem level_pos (k : ℕ) : 0 < level k := zero_lt_one.trans_le (level_ge_one k)

structure IsOccupation (w : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ w k
  ground_pos : 0 < w 0
  sixth : Summable (fun k => w k * level k ^ 6)

def sixthMoment (w : ℕ → ℝ) : ℝ := ∑' k, w k * level k ^ 6
def thresholdMass (w : ℕ → ℝ) : ℝ := ∑' k, w k / level k ^ 2
def statisticalFactor (w : ℕ → ℝ) : ℝ := thresholdMass w / w 0

theorem IsOccupation.summable {w : ℕ → ℝ} (hw : IsOccupation w) : Summable w := by
  apply Summable.of_nonneg_of_le hw.nonneg _ hw.sixth
  intro k
  calc
    w k = w k * 1 := (mul_one _).symm
    _ ≤ w k * level k ^ 6 := mul_le_mul_of_nonneg_left
      (one_le_pow₀ (level_ge_one k)) (hw.nonneg k)

theorem IsOccupation.threshold_summable {w : ℕ → ℝ} (hw : IsOccupation w) :
    Summable (fun k => w k / level k ^ 2) := by
  apply Summable.of_nonneg_of_le (fun k => div_nonneg (hw.nonneg k) (sq_nonneg _)) _ hw.summable
  exact fun k => div_le_self (hw.nonneg k) (one_le_pow₀ (level_ge_one k))

theorem IsOccupation.ground_le_thresholdMass {w : ℕ → ℝ} (hw : IsOccupation w) :
    w 0 ≤ thresholdMass w := by
  simpa [thresholdMass, level] using hw.threshold_summable.le_tsum 0
    (fun k _ => div_nonneg (hw.nonneg k) (sq_nonneg _))

theorem IsOccupation.thresholdMass_pos {w : ℕ → ℝ} (hw : IsOccupation w) :
    0 < thresholdMass w := hw.ground_pos.trans_le hw.ground_le_thresholdMass

theorem IsOccupation.sixthMoment_nonneg {w : ℕ → ℝ} (hw : IsOccupation w) :
    0 ≤ sixthMoment w :=
  tsum_nonneg (fun k => mul_nonneg (hw.nonneg k) (pow_nonneg (level_pos k).le _))

/-- The Basel sum includes a zero-th term equal to zero in mathlib;
shifting the index therefore preserves its value. -/
theorem reciprocal_level_sq_sum : (∑' k : ℕ, 1 / level k ^ 2) = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add 1
  rw [hasSum_zeta_two.tsum_eq] at h
  simpa [level] using h

theorem IsOccupation.factor_bounds {w : ℕ → ℝ} (hw : IsOccupation w) (hm : Antitone w) :
    1 ≤ statisticalFactor w ∧ statisticalFactor w ≤ Real.pi ^ 2 / 6 := by
  have hz : Summable (fun k : ℕ => 1 / level k ^ 2) := by
    simpa [level] using ((summable_nat_add_iff 1).2 hasSum_zeta_two.summable)
  have hu := hw.threshold_summable.tsum_le_tsum
    (g := fun k => w 0 * (1 / level k ^ 2))
    (fun k => by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hm (Nat.zero_le k)) (sq_nonneg _))
    (hz.mul_left (w 0))
  rw [tsum_mul_left, reciprocal_level_sq_sum] at hu
  refine ⟨(one_le_div hw.ground_pos).2 hw.ground_le_thresholdMass, ?_⟩
  exact (div_le_iff₀ hw.ground_pos).2 (by simpa [thresholdMass, mul_comm] using hu)

def filled (N k : ℕ) : ℝ := if k < N then 1 else 0

theorem filled_isOccupation {N : ℕ} (hN : 0 < N) : IsOccupation (filled N) where
  nonneg := fun k => by unfold filled; split <;> norm_num
  ground_pos := by simp [filled, hN]
  sixth := summable_of_ne_finset_zero (s := Finset.range N) (fun k hk => by
    have hn : ¬ k < N := fun h => hk (Finset.mem_range.mpr h)
    simp only [filled, ite_eq_right hn, zero_mul])

theorem filled_thresholdMass (N : ℕ) :
    thresholdMass (filled N) = ∑ k ∈ Finset.range N, 1 / level k ^ 2 := by
  unfold thresholdMass
  rw [tsum_eq_sum (s := Finset.range N) (fun k hk => by
    have hn : ¬ k < N := fun h => hk (Finset.mem_range.mpr h)
    simp only [filled, ite_eq_right hn, zero_div])]
  exact Finset.sum_congr rfl (fun k hk => by simp [filled, Finset.mem_range.mp hk])


@[simp] theorem single_thresholdMass : thresholdMass (filled 1) = 1 := by
  rw [filled_thresholdMass]
  norm_num [level]

@[simp] theorem two_thresholdMass : thresholdMass (filled 2) = 5 / 4 := by
  rw [filled_thresholdMass]
  norm_num [Finset.sum_range_succ, level]

theorem filled_factor {N : ℕ} (hN : 0 < N) :
    statisticalFactor (filled N) = ∑ k ∈ Finset.range N, 1 / level k ^ 2 := by
  simp [statisticalFactor, filled_thresholdMass, filled, hN]

/-- Grand-canonical occupations of the closed box with energies E₁ (k+1)². -/
def fermiDirac (β μ E₁ g : ℝ) (k : ℕ) : ℝ :=
  g / (1 + Real.exp (β * (E₁ * level k ^ 2 - μ)))

theorem fermiDirac_pos {β μ E₁ g : ℝ} (hg : 0 < g) (k : ℕ) :
    0 < fermiDirac β μ E₁ g k := by unfold fermiDirac; positivity

theorem fermiDirac_antitone {β μ E₁ g : ℝ} (hβ : 0 ≤ β) (hE : 0 ≤ E₁) (hg : 0 ≤ g) :
    Antitone (fermiDirac β μ E₁ g) := by
  intro i j hij
  have hlev : level i ≤ level j := by
    unfold level
    exact add_le_add_left (Nat.cast_le.mpr hij) _
  unfold fermiDirac
  apply div_le_div_of_nonneg_left hg (by positivity)
  exact add_le_add_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (level_pos i).le hlev 2) hE) _) hβ)) _

private theorem fd_upper {β μ E₁ g : ℝ} (hβ : 0 < β) (hE : 0 < E₁) (hg : 0 < g)
    (k : ℕ) : fermiDirac β μ E₁ g k ≤ g * Real.exp (β * μ) * Real.exp (-(β * E₁)) ^ (k+1) := by
  have hq : level k ≤ level k ^ 2 := by nlinarith [level_ge_one k, sq_nonneg (level k - 1)]
  have hpow := mul_le_mul_of_nonneg_left hq (mul_pos hβ hE).le
  have hc : -(β * (E₁ * level k ^ 2 - μ)) ≤ β * μ + ((k+1 : ℕ) : ℝ) * (-(β * E₁)) := by
    push_cast
    dsimp [level] at hpow ⊢
    linarith only [hpow]
  calc
    fermiDirac β μ E₁ g k ≤ g / Real.exp (β * (E₁ * level k ^ 2 - μ)) :=
      div_le_div_of_nonneg_left hg.le (Real.exp_pos _) (by linarith)
    _ = g * Real.exp (-(β * (E₁ * level k ^ 2 - μ))) := by rw [Real.exp_neg, div_eq_mul_inv]
    _ ≤ g * Real.exp (β * μ + ((k+1 : ℕ) : ℝ) * (-(β * E₁))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) hg.le
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul]; ring

theorem fermiDirac_isOccupation {β μ E₁ g : ℝ} (hβ : 0 < β) (hE : 0 < E₁) (hg : 0 < g) :
    IsOccupation (fermiDirac β μ E₁ g) := by
  let r := Real.exp (-(β * E₁))
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hβ hE))
  have hseries := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 6 (r := r) hr).comp_injective
    (show Function.Injective (fun k : ℕ => k+1) from Nat.succ_injective)
  have hmajor : Summable (fun k : ℕ => (g * Real.exp (β*μ) * r^(k+1)) * level k ^ 6) := by
    apply (hseries.mul_left (g * Real.exp (β*μ))).congr
    intro k
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, level]
    ring
  refine ⟨fun k => (fermiDirac_pos hg k).le, fermiDirac_pos hg 0, ?_⟩
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (fermiDirac_pos hg k).le (pow_nonneg (level_pos k).le _))
    _ hmajor
  exact fun k => mul_le_mul_of_nonneg_right (fd_upper hβ hE hg k) (pow_nonneg (level_pos k).le 6)

/-- Sum an orbital error bounded by the vertical rate a/(k+1) plus the
horizontal rate b (k+1)^3. Both raw summability and the summed estimate
are needed because Lean's totalized tsum is zero on nonsummable inputs. -/
theorem weighted_remainder_bound {w e : ℕ → ℝ} (hw : IsOccupation w) {a b : ℝ}
    (he : ∀ k, 0 ≤ e k) (h : ∀ k, e k ≤ a / level k + b * level k ^ 3) :
    Summable (fun k => w k * e k ^ 2) ∧
      (∑' k, w k * e k ^ 2) ≤ 2*a^2 * thresholdMass w + 2*b^2 * sixthMoment w := by
  let v := fun k => 2*a^2 * (w k / level k ^ 2)
  let h' := fun k => 2*b^2 * (w k * level k ^ 6)
  have hv : Summable v := hw.threshold_summable.mul_left _
  have hh : Summable h' := hw.sixth.mul_left _
  have hmaj (k : ℕ) : w k * e k ^ 2 ≤ v k + h' k := by
    have hs := pow_le_pow_left₀ (he k) (h k) 2
    have ht : (a / level k + b * level k ^ 3)^2 ≤ 2*(a / level k)^2 + 2*(b*level k^3)^2 := by
      nlinarith only [sq_nonneg (a / level k - b * level k ^ 3)]
    refine (mul_le_mul_of_nonneg_left (hs.trans ht) (hw.nonneg k)).trans_eq ?_
    dsimp [v, h']
    field_simp [(level_pos k).ne']
  have hsum := Summable.of_nonneg_of_le (fun k => mul_nonneg (hw.nonneg k) (sq_nonneg _)) hmaj (hv.add hh)
  refine ⟨hsum, (hsum.tsum_le_tsum hmaj (hv.add hh)).trans_eq ?_⟩
  rw [hv.tsum_add hh]
  dsimp [v, h', sixthMoment, thresholdMass]
  rw [tsum_mul_left, tsum_mul_left]


/-- Uniform convergence of the squared error divided by the statistical
threshold weight. Here e is the orbital error already divided by the
one-orbital scale d₁ t^(-3/2). The moving time window may be arbitrary. -/
theorem weighted_window_limit {ι T : Type*} {l : Filter ι} {I : ι → T → Prop}
    {w : ℕ → ℝ} (hw : IsOccupation w) {e : ι → T → ℕ → ℝ} {a b : ι → ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0))
    (h : ∀ᶠ q in l, ∀ t, I q t → ∀ k, 0 ≤ e q t k ∧
      e q t k ≤ a q / level k + b q * level k ^ 3) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in l, ∀ t, I q t →
      (∑' k, w k * e q t k ^ 2) / thresholdMass w < ε := by
  have hr : Tendsto (fun q => 2*(a q)^2 * thresholdMass w + 2*(b q)^2 * sixthMoment w)
      l (𝓝 0) := by
    simpa using ((((ha.pow 2).const_mul 2).mul_const (thresholdMass w)).add
      (((hb.pow 2).const_mul 2).mul_const (sixthMoment w)))
  intro ε hε
  filter_upwards [h, hr.eventually_lt_const (mul_pos hε hw.thresholdMass_pos)] with q hq hsmall
  intro t ht
  apply (div_lt_iff₀ hw.thresholdMass_pos).2
  exact ((weighted_remainder_bound hw (fun k => (hq t ht k).1)
    (fun k => (hq t ht k).2)).2).trans_lt hsmall


/-- Physical window form. A single eventual height works for all times and
all orbitals at each requested tolerance. No convergence rate is selected. -/
theorem weighted_window_of_uniform_orbitals
    {ι T : Type*} {l : Filter ι} {I : ι → T → Prop} {w : ℕ → ℝ}
    (hw : IsOccupation w) (e : ι → T → ℕ → ℝ) (D : ι → T → ℝ)
    (he : ∀ q t k, 0 ≤ e q t k)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ q in l, ∀ t, I q t → ∀ k,
      e q t k ≤ D q t * (η / level k + η * level k ^ 3)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in l, ∀ t, I q t →
      Summable (fun k => w k * e q t k ^ 2) ∧
      (∑' k, w k * e q t k ^ 2) ≤ ε * (D q t ^ 2 * thresholdMass w) := by
  intro ε hε
  let C := 2 * (thresholdMass w + sixthMoment w)
  have hC : 0 < C := mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
    hw.thresholdMass_pos hw.sixthMoment_nonneg)
  let η := min (1:ℝ) (ε * thresholdMass w / C)
  have hη : 0 < η := lt_min zero_lt_one (div_pos (mul_pos hε hw.thresholdMass_pos) hC)
  have hη1 : η ≤ 1 := min_le_left ..
  have hηC : η * C ≤ ε * thresholdMass w := (le_div_iff₀ hC).mp (min_le_right ..)
  have hηsq : η^2 ≤ η := by nlinarith only [mul_le_mul_of_nonneg_left hη1 hη.le]
  have hcoef : η^2 * C ≤ ε * thresholdMass w :=
    (mul_le_mul_of_nonneg_right hηsq hC.le).trans hηC
  filter_upwards [h η hη] with q hq
  intro t ht
  have hmode (k : ℕ) :
      e q t k ≤ (D q t * η) / level k + (D q t * η) * level k ^ 3 := by
    exact (hq t ht k).trans_eq (by ring)
  obtain ⟨hs, hb⟩ := weighted_remainder_bound hw (he q t) hmode
  refine ⟨hs, hb.trans ?_⟩
  calc
    _ = D q t ^ 2 * (η^2 * C) := by dsimp [C]; ring
    _ ≤ D q t ^ 2 * (ε * thresholdMass w) :=
      mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
    _ = _ := by ring

/-- Summed number-error bound. The freely chosen positive parameter δ
allows taking the window limit first and δ down to zero afterward.
No exchange of supremum and infinite sum is used. -/
theorem weighted_probability_error {w u m e : ℕ → ℝ} (hw : IsOccupation w)
    (hu : ∀ k, 0 ≤ u k) (hm : ∀ k, 0 ≤ m k) (he : ∀ k, |u k - m k| ≤ e k)
    (hU : Summable (fun k => w k * u k^2)) (hM : Summable (fun k => w k * m k^2))
    (hQ : Summable (fun k => w k * e k^2)) {δ : ℝ} (hδ : 0 < δ) :
    |(∑' k, w k * u k^2) - (∑' k, w k * m k^2)| ≤
      δ * (∑' k, w k * m k^2) + (1+1/δ) * (∑' k, w k * e k^2) := by
  let v := fun k => δ * (w k * m k ^ 2)
  let h' := fun k => (1+1/δ) * (w k * e k ^ 2)
  have hv : Summable v := hM.mul_left _
  have hh : Summable h' := hQ.mul_left _
  have bound (k : ℕ) : ‖w k * u k^2 - w k * m k^2‖ ≤ v k + h' k := by
    have he0 := (abs_nonneg (u k-m k)).trans (he k)
    have hdiff := (abs_le.mp (he k)).2
    have hsum : u k+m k ≤ 2*m k+e k := by linarith
    have hprod := mul_le_mul (he k) hsum (add_nonneg (hu k) (hm k)) he0
    have hYoung : e k * (2*m k+e k) ≤ δ * m k^2 + (1+1/δ)* e k^2 := by
      apply le_of_mul_le_mul_right (a := δ) _ hδ
      calc
        _ ≤ e k * (2*m k+e k)*δ + (δ*m k-e k)^2 := le_add_of_nonneg_right (sq_nonneg _)
        _ = _ := by field_simp [hδ.ne']; ring
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hw.nonneg k), sq_sub_sq,
      abs_mul, abs_of_nonneg (add_nonneg (hu k) (hm k)), mul_comm (u k + m k) |u k - m k|]
    refine (mul_le_mul_of_nonneg_left (hprod.trans hYoung) (hw.nonneg k)).trans_eq ?_
    dsimp [v, h']
    ring
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg (w k*u k^2-w k*m k^2))
    bound (hv.add hh)
  have H := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum bound (hv.add hh))
  rw [Real.norm_eq_abs, hU.tsum_sub hM, hv.tsum_add hh] at H
  simpa only [v, h', tsum_mul_left] using H


/-- A uniform bound of order o(1) relative to the squared model norm
implies a uniform relative error in the one-body number. -/
theorem weighted_probability_window {ι T : Type*} {l : Filter ι} {I : ι → T → Prop}
    {w : ℕ → ℝ} (hw : IsOccupation w) (u m e : ι → T → ℕ → ℝ)
    (hd : ∀ᶠ q in l, ∀ t, I q t →
      (∀ k, 0 ≤ u q t k ∧ 0 ≤ m q t k ∧ |u q t k - m q t k| ≤ e q t k) ∧
      Summable (fun k => w k * u q t k ^ 2) ∧ Summable (fun k => w k * m q t k ^ 2) ∧
      Summable (fun k => w k * e q t k ^ 2) ∧ 0 < ∑' k, w k * m q t k ^ 2)
    (hr : ∀ η : ℝ, 0 < η → ∀ᶠ q in l, ∀ t, I q t →
      (∑' k, w k * e q t k ^ 2) ≤ η * (∑' k, w k * m q t k ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in l, ∀ t, I q t →
      |(∑' k, w k * u q t k^2) - (∑' k, w k * m q t k^2)| /
        (∑' k, w k * m q t k ^ 2) < ε := by
  intro ε hε
  let δ := min (1:ℝ) (ε/4)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left ..
  have hδε : δ ≤ ε/4 := min_le_right ..
  have hδsq : δ^2 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_left hδ1 hδ.le]
  filter_upwards [hd, hr (δ^2) (sq_pos_of_pos hδ)] with q hdq hrq
  intro t ht
  obtain ⟨h, hU, hM, hQ, hpos⟩ := hdq t ht
  let M := ∑' k, w k * m q t k ^ 2
  have hmpos : 0 < M := hpos
  have H := weighted_probability_error hw (fun k => (h k).1) (fun k => (h k).2.1)
    (fun k => (h k).2.2) hU hM hQ hδ
  apply (div_lt_iff₀ hpos).2
  apply H.trans_lt
  change δ * M + (1 + 1 / δ) * (∑' k, w k * e q t k ^ 2) < ε * M
  calc
    _ ≤ δ * M + (1 + 1 / δ) * (δ^2 * M) := by
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left (hrq t ht) (by positivity)
    _ = (2*δ+δ^2)*M := by field_simp [hδ.ne']; ring
    _ < ε*M := mul_lt_mul_of_pos_right (by linarith) hmpos

end ABCFormal.FermiGas
end

/-! ## Spectral representation of the occupied orbitals -/
noncomputable section
namespace ABCFormal.FermiGas
open Complex Set Filter MeasureTheory ProfileBox ProfileBasis ProfileWall ProfileCapGreen
open ProfileEndpoint ProfileModel ProfileModel.Barrier MovingGreen MovingBoundary MovingEvolution
open scoped Topology Interval

/-- The boundary-value construction uses continuous real-line representatives.
Only their restrictions to the positive half-line enter the state. -/
def modeInput (a : ℝ) (k : ℕ) (x : ℝ) : ℂ := if x ≤ a then (boxMode a k x : ℂ) else 0

theorem modeInput_cont {a : ℝ} (ha : 0<a) (k : ℕ) : Continuous (modeInput a k) := by
  apply continuous_if_le continuous_id continuous_const
    (continuous_ofReal.comp (boxMode_cont a k)).continuousOn continuous_const.continuousOn
  intro x hx
  change x=a at hx
  subst x
  change (boxMode a k a : ℂ) = 0
  exact_mod_cast boxMode_right ha k

def modeVector (B : Barrier) (k : ℕ) : Twilight.HalfLineSpace :=
  preparedState B (modeInput_cont B.well_pos k) (h:=1) zero_lt_one

theorem modeVector_ae (B : Barrier) (k : ℕ) :
    (modeVector B k : ℝ → ℂ) =ᵐ[Twilight.halfLineMeasure] modeInput B.a k := by
  apply (prepared_memLp B (modeInput_cont B.well_pos k) (h:=1) zero_lt_one).coeFn_toLp.trans
  apply ae_of_all
  intro x
  have hba := lt_add_of_pos_right B.a B.width_pos
  by_cases hx : B.a+B.d≤x
  · simp [prepared, ProfileTransfer.join, hx, modeInput, not_le_of_gt hba, not_le_of_gt (hba.trans_le hx)]
  · simp [prepared, ProfileTransfer.join, hx]

theorem modeVector_zero_extended (B : Barrier) (k : ℕ) :
    (modeVector B k : ℝ→ℂ) =ᵐ[Twilight.halfLineMeasure]
      (Ioc (0:ℝ) B.a).indicator (fun x => (boxMode B.a k x:ℂ)) := by
  have hpos : ∀ᵐ x ∂Twilight.halfLineMeasure, 0<x :=
    ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi
  filter_upwards [modeVector_ae B k,hpos] with x hx h
  by_cases hxa : x≤B.a <;> simp [hx,modeInput,h,hxa]

@[simp] theorem modeVector_ground (B : Barrier) : modeVector B 0 = boxedState B := by
  apply Lp.ext
  have hbox := (prepared_memLp B (boxInput_cont B.well_pos) (h:=1) zero_lt_one).coeFn_toLp
  change (boxedState B : ℝ→ℂ) =ᵐ[Twilight.halfLineMeasure] prepared B (boxInput B.a) 1 at hbox
  filter_upwards [modeVector_ae B 0,hbox] with x hx hy
  rw [hx,hy,prepared_box_eq]
  simp [modeInput,boxInput]

/-- Changing variables to the unit well identifies every pairwise inner
product with the finite sine integral on that well. -/
theorem boxMode_inner {a : ℝ} (ha : 0<a) (k l : ℕ) :
    (∫ x : ℝ in (0:ℝ)..a, (boxMode a k x:ℂ)*(boxMode a l x:ℂ)) =
      if k=l then 1 else 0 := by
  let f := fun x : ℝ => Twilight.sineModeFunction k x * Twilight.sineModeFunction l x
  let A : ℝ := Real.sqrt (2/a)
  have hz (j : ℕ) (x : ℝ) :
      (boxMode a j x:ℂ) = (A:ℂ)*Twilight.sineModeFunction j (a⁻¹*x) := by
    have h : modeFreq a j*x = ((j:ℝ)+1)*Real.pi*(a⁻¹*x) := by
      dsimp [modeFreq, freq]
      ring
    simp [boxMode, A, Twilight.sineModeFunction, h]
  have hprod (x : ℝ) : (boxMode a k x:ℂ)*(boxMode a l x:ℂ) = (A:ℂ)^2*f (a⁻¹*x) := by
    rw [hz k x, hz l x]
    dsimp [f]
    ring
  have hA : (A:ℂ)^2=2/(a:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0≤2/a by positivity)
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left f (inv_ne_zero ha.ne'), mul_zero,
    inv_mul_cancel₀ ha.ne', inv_inv, hA, Complex.real_smul]
  change 2/(a:ℂ)*((a:ℂ)*(∫ x : ℝ in (0:ℝ)..1,
    Twilight.sineModeFunction k x * Twilight.sineModeFunction l x)) = _
  rw [Twilight.integral_sineMode_mul]
  by_cases he : k=l
  · simp only [ite_eq_left he]
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
  · simp [he]

theorem modeVector_inner (B : Barrier) (k l : ℕ) :
    @inner ℂ Twilight.HalfLineSpace _ (modeVector B k) (modeVector B l) =
      if k=l then 1 else 0 := by
  let f := fun x : ℝ => (boxMode B.a k x:ℂ)*(boxMode B.a l x:ℂ)
  rw [L2.inner_def]
  have he : (fun x => @inner ℂ ℂ _ (modeVector B k x) (modeVector B l x)) =ᵐ[Twilight.halfLineMeasure]
      (Iic B.a).indicator f := by
    filter_upwards [modeVector_ae B k, modeVector_ae B l] with x hk hl
    by_cases hx : x≤B.a <;> simp [hk, hl, modeInput, f, hx, mul_comm]
  rw [integral_congr_ae he]
  change (∫ x in Ioi (0:ℝ), (Iic B.a).indicator f x) = _
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, ←intervalIntegral.integral_of_le B.well_pos.le]
  exact boxMode_inner B.well_pos k l

theorem modeVector_norm (B : Barrier) (k : ℕ) : ‖modeVector B k‖=1 := by
  have h := norm_sq_eq_re_inner (𝕜:=ℂ) (modeVector B k)
  have hi : @inner ℂ Twilight.HalfLineSpace _ (modeVector B k) (modeVector B k) = 1 :=
    (modeVector_inner B k k).trans (ite_eq_left rfl)
  rw [hi, RCLike.one_re] at h
  nlinarith [norm_nonneg (modeVector B k)]

def modeMultiplier (B : Barrier) (k : ℕ) (q x : ℝ) :=
  B.sourceMultiplier q x (modeSource B.a k)

def modeGreen (B : Barrier) (k : ℕ) (q x t : ℝ) : ℂ :=
  fullFourier (B.stripSource q x (modeSource B.a k)) t

private def projectedKernel (a : ℝ) (k : ℕ) (x : ℝ) (F H : ℂ → ℂ) (p : ℂ) :=
  (∫ y : ℝ in (0:ℝ)..a, mode p (min x y) *
    (F p*Complex.cos (p*(max x y:ℝ))+H p*mode p (max x y)) *
    (boxMode a k y:ℂ))/F p

private def regularProjection (a : ℝ) (k : ℕ) (x : ℝ) (p : ℂ) :=
  ∫ y : ℝ in (0:ℝ)..a, mode p (min x y) * Complex.cos (p*(max x y:ℝ)) * (boxMode a k y:ℂ)

private theorem continuous_mode_space (p : ℂ) : Continuous (mode p) := by
  have hpair : Continuous (fun y : ℝ => (p,y)) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def] using! mode_joint.comp hpair

set_option maxHeartbeats 900000 in
private theorem split_kernel (a : ℝ) (k : ℕ) (x : ℝ) (F H : ℂ → ℂ) (p : ℂ) :
    projectedKernel a k x F H p =
      (F p * regularProjection a k x p + H p * mode p x * modeSource a k (p^2))/F p := by
  let f := fun y : ℝ => mode p (min x y) * Complex.cos (p*(max x y:ℝ)) * (boxMode a k y:ℂ)
  let g := fun y : ℝ => mode p y * (boxMode a k y:ℂ)
  have hm (y : ℝ) : mode p (min x y)*mode p (max x y) = mode p x*mode p y := by
    rcases le_total x y with h|h <;> simp [h,mul_comm]
  have eqn (y : ℝ) : mode p (min x y) *
      (F p*Complex.cos (p*(max x y:ℝ))+H p*mode p (max x y))*(boxMode a k y:ℂ) =
      F p*f y + (H p*mode p x)*g y := by
    dsimp [f,g]
    linear_combination H p*(boxMode a k y:ℂ)*hm y
  have hmode := continuous_mode_space p
  have hf : Continuous f := by
    dsimp [f]
    apply Continuous.mul _ (Complex.continuous_ofReal.comp (boxMode_cont a k))
    apply Continuous.mul (hmode.comp (continuous_const.min continuous_id))
    fun_prop
  have hg : Continuous g := hmode.mul (Complex.continuous_ofReal.comp (boxMode_cont a k))
  simp only [projectedKernel,eqn,intervalIntegral.integral_add
    ((continuous_const.fun_mul hf).intervalIntegrable ..) ((continuous_const.fun_mul hg).intervalIntegrable ..),
    intervalIntegral.integral_const_mul]
  simp only [regularProjection,modeSource,mode_energy,f,g]

private theorem mode_even (p : ℂ) (x : ℝ) : mode (-p) x = mode p x := by
  rw [← mode_energy, neg_sq, mode_energy]

private theorem regular_even (a : ℝ) (k : ℕ) (x : ℝ) (p : ℂ) :
    regularProjection a k x (-p) = regularProjection a k x p := by
  simp only [regularProjection, mode_even, neg_mul, Complex.cos_neg]

private theorem projected_jump {V : ℝ→ℝ} (f g : ProfileTransfer.Column V) {a d : ℝ} (hd : 0≤d)
    (hf : ∀ z, f.y z 0=1 ∧ f.v z 0=0) (hg : ∀ z, g.y z 0=0 ∧ g.v z 0=1)
    (k : ℕ) (x : ℝ) (p : ℂ) (hne : delta f g a d (p^2) ≠ 0) :
    (projectedKernel a k x (ProfileEndpoint.jost f g a d) (ProfileEndpoint.slope f g a d) p -
      projectedKernel a k x (ProfileEndpoint.jost f g a d) (ProfileEndpoint.slope f g a d) (-p))/(2*(Real.pi:ℂ)*I) =
      p*sourceDensity f g a d x (modeSource a k) (p^2) := by
  have hpairs := pair f g a d p
  obtain ⟨hp,hm⟩ := mul_ne_zero_iff.mp (hpairs ▸ hne)
  let F := ProfileEndpoint.jost f g a d
  let H := ProfileEndpoint.slope f g a d
  have hw : H p*F (-p)-H (-p)*F p=2*I*p := by
    apply slope_wedge f g a d p
    simpa [ProfileBasis.wedge, ProfileBasis.state,(hf _).1,(hf _).2,(hg _).1,(hg _).2,mul_comm]
      using ProfileBasis.wedge_constant (ProfileBasis.state f (p^2)) (ProfileBasis.state g (p^2)) hd
  rw [split_kernel,split_kernel,regular_even,mode_even,neg_sq,sourceDensity,mode_energy,←hpairs]
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change F p≠0 at hp
  change F (-p)≠0 at hm
  change ((F p*_+H p*_*_)/F p - (F (-p)*_+H (-p)*_*_)/F (-p))/_=
    p*(mode p x*modeSource a k (p^2)/((Real.pi:ℂ)*(F p*F (-p))))
  field_simp [hp,hm,hπ,Complex.I_ne_zero]
  linear_combination (norm:=ring) mode p x*modeSource a k (p^2)*hw

set_option maxHeartbeats 900000 in
private theorem ordered_mode (B : Barrier) (k : ℕ) (q : ℝ) (p : ℂ) (h : ℝ)
    {x : ℝ} (hx : x∈Ico 0 B.a) :
    ordered B q p (modeInput B.a k) h x =
      projectedKernel B.a k x (B.jost q) (B.spatialSlope q) p := by
  let b := B.a+B.d
  let s := state (B.regular q) (p^2)
  let o := outgoing (B.greenBasis q) (B.regular q) b p
  let f := modeInput B.a k
  let O := fun y : ℝ => B.jost q p*Complex.cos (p*(y:ℂ))+B.spatialSlope q p*mode p y
  have hs (y : ℝ) (hy : y∈Ico 0 B.a) : s.y y=mode p y := by
    rw [←mode_energy]; exact (regular_well B.finite hy.2 q (p^2)).1
  have ho (y : ℝ) (hy : y∈Ico 0 B.a) : o.y y=O y := outgoing_well B q p hy
  have hf : Continuous f := modeInput_cont B.well_pos k
  have hR : (∫ y in x..b, o.y y*f y)=∫ y in x..B.a, o.y y*f y := by
    rw [←intervalIntegral.integral_add_adjacent_intervals
      ((o.cy.fun_mul hf).intervalIntegrable x B.a) ((o.cy.fun_mul hf).intervalIntegrable B.a b)]
    have hz : (∫ y in B.a..b, o.y y*f y)=0 := by
      rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right B.width_pos.le)]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      simp [f,modeInput,not_le_of_gt hy.1]
    rw [hz,add_zero]
  have hf' : f b=0 := by simp [f,b,modeInput,not_le_of_gt (lt_add_of_pos_right _ B.width_pos)]
  let G := fun y : ℝ => mode p (min x y)*O (max x y)*(boxMode B.a k y:ℂ)
  have hM : Continuous (mode p) := mode_joint.comp (continuous_const.prodMk continuous_id)
  have hcos : Continuous (fun y : ℝ => Complex.cos (p*(y:ℂ))) :=
    Complex.continuous_cos.comp (continuous_const.fun_mul Complex.continuous_ofReal)
  have hO : Continuous O := (continuous_const.fun_mul hcos).fun_add (continuous_const.fun_mul hM)
  have hG : Continuous G := ((hM.comp (continuous_const.min continuous_id)).fun_mul
    (hO.comp (continuous_const.max continuous_id))).fun_mul (Complex.continuous_ofReal.comp (boxMode_cont _ _))
  have hL : (∫ y in (0:ℝ)..x, G y)=o.y x*left s.y f x := by
    rw [left,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    have hya := hy.2.trans_lt hx.2
    simp [G,min_eq_right hy.2,max_eq_left hy.2,hs y ⟨hy.1,hya⟩,ho x hx,f,modeInput,hya.le]
    ring
  have hU : (∫ y in x..B.a, G y) = s.y x*(∫ y in x..B.a, o.y y*f y) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    have hn : ∀ᵐ y : ℝ ∂volume, y≠B.a := by simp [ae_iff]
    filter_upwards [hn] with y hne hy
    rw [uIoc_of_le hx.2.le] at hy
    have hya := lt_of_le_of_ne hy.2 hne
    simp [G,min_eq_left hy.1.le,max_eq_right hy.1.le,hs x hx,ho y ⟨hx.1.trans hy.1.le,hya⟩,
      f,modeInput,hy.2,mul_assoc]
  change (o.y x*left s.y f x+s.y x*right o.y f b (f b/_) x) / _ = (∫ y in (0:ℝ)..B.a,G y)/_
  rw [right,hf',zero_div,add_zero,hR,B.full_wall,←hL,←hU,
    intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
  rfl

private theorem mode_jump_density (B : Barrier) (k : ℕ) (q : ℝ)
    {w : ℝ→ℂ} (hw : IntegrableOn w (Ioc 0 B.a)) {E : ℝ} (hE : 0<E) :
    (observed B q (modeInput B.a k) w 1 (momentum true E 0) -
      observed B q (modeInput B.a k) w 1 (momentum false E 0))/(2*(Real.pi:ℂ)*I) =
      ∫ x in Ioc 0 B.a, w x * B.stripSource q x (modeSource B.a k) E := by
  rw [observed_jump B q (modeInput_cont B.well_pos k) hw, ite_eq_right (not_le.mpr hE)]
  apply integral_congr_ae
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=0) (b:=B.a))]
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo 0 B.a) measurableSet_Ioo] with x hx
  have hi : x∈Ico 0 B.a := ⟨hx.1.le,hx.2⟩
  rw [kernel_eq_ordered,kernel_eq_ordered,ordered_mode B k q _ 1 hi,ordered_mode B k q _ 1 hi]
  apply congrArg (w x * ·)
  let f := ProfileTransfer.neumann B.finite q
  let g := ProfileBasis.dirichlet B.finite q
  have h0 : ProfileEndpoint.jost f g B.a B.d 0 ≠ 0 := B.jost_physical_ne_zero q (by simp)
  have hδ := real_axis_nonzero f g B.width_pos.le (ProfileTransfer.neumann_initial B.finite q)
    (ProfileBasis.dirichlet_initial B.finite q) h0 hE.le
  have hs : (Real.sqrt E:ℂ)^2 = (E:ℂ) := by exact_mod_cast Real.sq_sqrt hE.le
  have hj := projected_jump f g B.width_pos.le (ProfileTransfer.neumann_initial B.finite q)
    (ProfileBasis.dirichlet_initial B.finite q) k x (Real.sqrt E:ℂ) (hs ▸ hδ)
  have hjost : ProfileEndpoint.jost f g B.a B.d = B.jost q := rfl
  have hslope : ProfileEndpoint.slope f g B.a B.d = B.spatialSlope q := by
    funext p
    rfl
  change _ = (Real.sqrt E:ℂ) * modeMultiplier B k q x ((Real.sqrt E:ℂ)^2) at hj
  have hroot : (Real.sqrt E:ℂ) = rootEnergy (E:ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hE.le, rootEnergy]; push_cast; rfl
  rw [hs] at hj
  simpa only [hjost, hslope, stripSource, ← hroot, modeMultiplier] using hj

theorem mode_evolution_eq_green (B : Barrier) (k : ℕ) (q t : ℝ) :
    (halfLineUnitaryEvolution B q t (modeVector B k) : ℝ→ℂ)
      =ᵐ[volume.restrict (Ioc 0 B.a)] fun x => modeGreen B k q x t := by
  have h0 : B.jost q 0 ≠ 0 := by rw [B.jost_zero]; exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  exact prepared_state_identification B q t (modeInput_cont B.well_pos k) (h:=1) zero_lt_one
    (fun x E => B.stripSource q x (modeSource B.a k) E)
    (source_joint_integrable (ProfileTransfer.neumann B.finite q) (ProfileBasis.dirichlet B.finite q)
      B.well_pos.le B.width_pos.le (ProfileTransfer.neumann_initial B.finite q)
      (ProfileBasis.dirichlet_initial B.finite q) (B.finite.scale (q^2)) h0
      (fun z _ => modeSource_analytic k B.well_pos.le z) (modeSource_high k B.well_pos))
    (fun w hw => ae_of_all _ fun E hE => mode_jump_density B k q hw hE)

def modeMomentumSource (B : Barrier) (k : ℕ) (_q : ℝ) (p : ℂ) := modeSource B.a k (p^2)

theorem mode_contour (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) :
    ∀ᶠ q in atTop, ∀ k : ℕ, ∀ t : ℝ, 0≤t → ∀ x : ℝ,
      modeGreen B k q x t =
        MovingWindow.poleTerm B P (modeMomentumSource B k) q x t +
        movingCut (modeMultiplier B k) P q x t +
        MovingContour.horizontal (B.stripSource q x (modeSource B.a k)) (2*Gamma P q) t := by
  filter_upwards [B.ground_strip_geometry hP] with q G
  intro k t ht x
  simpa only [modeGreen, MovingWindow.poleTerm, modeMomentumSource, modeMultiplier, movingCut,
    neg_mul, sub_eq_add_neg] using B.source_shift G.momentum_pos G.energy_pos G.above_bottom
    G.below_axis G.thin ht G.root G.simple G.only
    (fun z _ => modeSource_analytic k B.well_pos.le z) (modeSource_high k B.well_pos) x

theorem mode_unitary_contour (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) :
    ∀ᶠ q in atTop, ∀ k : ℕ, ∀ t : ℝ, 0≤t →
      (halfLineUnitaryEvolution B q t (modeVector B k) : ℝ→ℂ)
        =ᵐ[volume.restrict (Ioc 0 B.a)] fun x =>
          MovingWindow.poleTerm B P (modeMomentumSource B k) q x t +
          movingCut (modeMultiplier B k) P q x t +
          MovingContour.horizontal (B.stripSource q x (modeSource B.a k)) (2*Gamma P q) t := by
  filter_upwards [mode_contour B hP] with q hq
  intro k t ht
  exact (mode_evolution_eq_green B k q t).trans (ae_of_all _ (hq k t ht))

end ABCFormal.FermiGas
end

/-! ## The horizontal contour -/
noncomputable section
namespace ABCFormal.FermiGas
open Set Filter Complex MeasureTheory ProfileBox ProfileEndpoint ProfileBasis ProfileTransfer
open ProfileModel ProfileModel.Barrier MovingBottom MovingContour MovingWindow
open scoped Topology

private theorem mode_point (B : Barrier) (k : ℕ) {q x U J H : ℝ} {z : ℂ}
    (hj : pairBound B q z H) (hu : ‖rootEnergy z*Square.well 0 x z‖≤U)
    (hv : ‖modeSource B.a k z‖ ≤ J) :
    ‖B.stripSource q x (modeSource B.a k) z‖ ≤ U*J*H*H/Real.pi := by
  let p := rootEnergy z
  let F := B.jost q p
  let G := B.jost q (-p)
  have hpair := pair (neumann B.finite q) (dirichlet B.finite q) B.a B.d p
  have hs : p^2=z := Twilight.energySqrt_sq z
  rw [hs] at hpair
  have he : B.stripSource q x (modeSource B.a k) z =
      (p*Square.well 0 x z)*modeSource B.a k z*F⁻¹*G⁻¹/(Real.pi:ℂ) := by
    unfold stripSource sourceMultiplier sourceDensity
    change F*G = _ at hpair
    rw [←hpair]
    dsimp only [p]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  have hU := (norm_nonneg _).trans hu
  have hJ := (norm_nonneg _).trans hv
  have hH := (norm_nonneg _).trans hj.2.2.1
  exact mul_le_mul (mul_le_mul (mul_le_mul hu hv (norm_nonneg _) hU) hj.2.2.1 (norm_nonneg _)
    (mul_nonneg hU hJ)) hj.2.2.2 (norm_nonneg _) (mul_nonneg (mul_nonneg hU hJ) hH)

/-- The unsquared L¹ cost of the bottom ray is cubic in the mode number.
The bound holds with one barrier-height threshold for all modes. -/
theorem mode_bottom_bound (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ q in atTop, ∀ k : ℕ, ∀ x∈Icc 0 B.a,
      (∫ E in Ioi (0:ℝ), ‖B.stripSource q x (modeSource B.a k) (pt E (-(2*Gamma P q)))‖) ≤
        C*B.K q^4*((k:ℝ)+1)^3 := by
  obtain ⟨R,A,hR,hA,hsource⟩ := modeSource_strip_bound B
  obtain ⟨_,U,_,_,hU,hfree⟩ := free_factors B 1
  let M := ∫ E in Ioi (0:ℝ), majorant R E
  have hM : 0≤M := by
    apply integral_nonneg
    intro E
    dsimp [majorant]
    split_ifs with h
    · exact zero_le_one
    · exact Real.rpow_nonneg (zero_le_one.trans (hR.trans (le_of_not_ge h))) _
  have hu := zero_le_one.trans hU
  refine ⟨U*A*M,by positivity,?_⟩
  filter_upwards [full_inverse B hP, width_bounds B hP] with q hj hδ
  intro k x hx
  let δ := 2*Gamma P q
  let n : ℝ := (k:ℝ)+1
  let D := fun E : ℝ => B.stripSource q x (modeSource B.a k) (bottom E δ)
  have hm : AEStronglyMeasurable D (volume.restrict (Ioi 0)) :=
    meas_density B q x δ (modeSource B.a k) (fun z _ => modeSource_analytic k B.well_pos.le z) hj
  have h (E : ℝ) (hE : 0<E) : ‖D E‖ ≤ (U*A*B.K q^4*n^3)*majorant R E := by
    let z := bottom E δ
    have hre : 0≤z.re := by simpa only [z,bottom_re] using hE.le
    have hi : |z.im|≤1 := by simpa only [z,δ,bottom_im,abs_neg,abs_of_pos hδ.1] using hδ.2.1
    have bound := mode_point B k (hj E hE.le) (hfree z hre hi x hx).1 (hsource k z hre hi)
    rw [show z.re = E from bottom_re E δ] at bound
    have hma : 0≤majorant R E := by dsimp [majorant]; split <;> positivity
    have hπ : 1≤Real.pi := by linarith [Real.pi_gt_three]
    change ‖D E‖ ≤ U*(A*n^3*majorant R E)*B.K q^2*B.K q^2/Real.pi at bound
    apply bound.trans
    calc _ ≤ U*(A*n^3*majorant R E)*B.K q^2*B.K q^2 :=
            div_le_self (by dsimp [n]; positivity) hπ
         _ = _ := by ring
  have hbound := (integrate_majorant (zero_lt_one.trans_le hR) hm h).2
  have hpt (E : ℝ) : pt E (-δ)=bottom E δ := by simp [pt,bottom,sub_eq_add_neg]
  change (∫ E in Ioi (0:ℝ), ‖B.stripSource q x (modeSource B.a k) (pt E (-δ))‖) ≤ _
  simp_rw [hpt]
  calc _ ≤ (U*A*B.K q^4*n^3)*M := hbound
       _ = _ := by dsimp only [n]; ring

theorem mode_horizontal_small (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {η : ℝ} (hη : 0<η) :
    ∀ᶠ q in atTop, ∀ k : ℕ, ∀ x∈Icc 0 B.a, ∀ t : ℝ, InWindow B P q t →
      B.K q^2*t^(3/2:ℝ)*‖horizontal (B.stripSource q x (modeSource B.a k)) (2*Gamma P q) t‖ ≤
        η*((k:ℝ)+1)^3 := by
  obtain ⟨C,hC,hbottom⟩ := mode_bottom_bound B hP
  filter_upwards [hbottom,B.K_top.eventually_ge_atTop 1,window_pos_eventually B hP,
    horizontal_scale B hP C η hη] with q hq hK hpos hsmall
  intro k x hx t ht
  let n : ℝ := (k:ℝ)+1
  let e := Real.exp (-2*(Gamma P q*t))
  have he : 0≤e := (Real.exp_pos _).le
  have ht' := (hpos t ht).le
  have hn : 0≤n^3 := by dsimp [n]; positivity
  have hray := norm_horizontal_le (B.stripSource q x (modeSource B.a k)) (2*Gamma P q) t
  have hexp : Real.exp (-(2*Gamma P q)*t) = e := by dsimp [e]; congr 1; ring
  rw [hexp] at hray
  have hH := hray.trans (mul_le_mul_of_nonneg_left (hq k x hx) he)
  calc
    _ ≤ B.K q^2*t^(3/2:ℝ)*(e*(C*B.K q^4*n^3)) :=
      mul_le_mul_of_nonneg_left hH (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht' _))
    _ = (C*t^(3/2:ℝ)*e*n^3)*B.K q^6 := by ring
    _ ≤ (C*t^(3/2:ℝ)*e*n^3)*B.K q^10 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hK (by decide : 6≤10)) (by positivity)
    _ = (C*B.K q^10*t^(3/2:ℝ)*e)*n^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsmall t ht).le hn

end ABCFormal.FermiGas
end

/-! ## Uniform weighted moving-window error -/
noncomputable section
namespace ABCFormal.FermiGas
open Complex Set Filter MeasureTheory ProfileBox ProfileEndpoint ProfileModel ProfileModel.Barrier
open MovingWindow MovingEvolution
open scoped Topology Interval

private theorem eventually_forall_modes {G : ℝ → ℕ → Prop}
    (h : ∀ N : ℝ → ℕ, ∀ᶠ q in atTop, G q (N q)) :
    ∀ᶠ q in atTop, ∀ k, G q k := by
  classical
  let N := fun q => if H : ∃ k, ¬ G q k then Classical.choose H else 0
  filter_upwards [h N] with q hq k
  by_contra hk
  have H : ∃ i, ¬ G q i := ⟨k, hk⟩
  exact (Classical.choose_spec H) (by simpa [N, H] using hq)

private def cutError (B : Barrier) (P : ℝ → ℂ) (q x t : ℝ) (J : ℂ → ℂ) : ℂ :=
  (B.K q : ℂ)^2 * (t^(3/2:ℝ) • movingCut (fun r y => B.sourceMultiplier r y J) P q x t -
    fourierLead (B.sourceMultiplier q x J 0))

private theorem cutError_mul (B : Barrier) (P : ℝ → ℂ) (q x t : ℝ) (J : ℂ → ℂ) (c : ℂ) :
    cutError B P q x t (fun z => c * J z) = c * cutError B P q x t J := by
  have hm (z : ℂ) : B.sourceMultiplier q x (fun u => c * J u) z =
      c * B.sourceMultiplier q x J z := by
    unfold sourceMultiplier ProfileEndpoint.sourceDensity
    ring
  let f := fun s : ℝ => rootEnergy (-I) * B.sourceMultiplier q x J (((-s:ℝ):ℂ)*I)
  have hf : (fun s : ℝ => rootEnergy (-I) *
      B.sourceMultiplier q x (fun u => c * J u) (((-s:ℝ):ℂ)*I)) = fun s => c * f s := by
    funext s
    rw [hm]
    dsimp only [f]
    ring
  have hlin (d : ℝ) : finiteThreshold (fun s => c * f s) d t = c * finiteThreshold f d t := by
    unfold finiteThreshold
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y _
    simp only [Complex.real_smul]
    ring
  unfold cutError movingCut
  rw [hf, hlin, hm]
  dsimp only [f, fourierLead]
  simp only [Complex.real_smul]
  ring

private theorem vertical_family (B : Barrier) {P : ℝ → ℂ} (hP : B.GroundPole P)
    (J : ℕ → ℂ → ℂ) (N : ℝ → ℕ)
    (hhol : ∀ k z, AnalyticAt ℂ (J k) z)
    (hpath : ∀ Z : ℝ → ℂ, Tendsto Z atTop (𝓝 0) → Tendsto (fun q => J (N q) (Z q)) atTop (𝓝 1))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ q in atTop, ∀ x∈Icc 0 B.a, ∀ t : ℝ, 8*B.action q≤Gamma P q*t →
      ‖cutError B P q x t (J (N q))‖ < δ := by
  have H := B.moving_vertical_source hP (J:=fun q => J (N q)) hpath
    (Eventually.of_forall fun q z _ => hhol (N q) z) δ hδ
  filter_upwards [H] with q hq x hx t ht
  simpa only [cutError,movingCut,sourceMultiplier] using hq x hx t ht

private theorem vertical_family_uniform (B : Barrier) {P : ℝ → ℂ} (hP : B.GroundPole P)
    (J : ℕ → ℂ → ℂ) (hhol : ∀ k z, AnalyticAt ℂ (J k) z)
    (hpath : ∀ (N : ℝ → ℕ) (Z : ℝ → ℂ), Tendsto Z atTop (𝓝 0) →
      Tendsto (fun q => J (N q) (Z q)) atTop (𝓝 1))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ q in atTop, ∀ k : ℕ, ∀ x∈Icc 0 B.a, ∀ t : ℝ, 8*B.action q≤Gamma P q*t →
      ‖cutError B P q x t (J k)‖ < δ :=
  eventually_forall_modes fun N => vertical_family B hP J N hhol (hpath N) δ hδ

private theorem analytic_unitSource (B : Barrier) (k : ℕ) (z : ℂ) :
    AnalyticAt ℂ (unitSource B.a k) z := by
  unfold unitSource
  exact (modeSource_analytic k B.well_pos.le z).div
    (analyticAt_const (v:=modeSource B.a k 0)) (modeSource_zero_ne B.well_pos k)

/-- The vertical error carries the inverse physical mode number on the entire
descending cut, with one height threshold for all orbitals. -/
theorem mode_cut_compare (B : Barrier) {P : ℝ → ℂ} (hP : B.GroundPole P)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in atTop, ∀ k : ℕ, ∀ x ∈ Icc 0 B.a, ∀ t : ℝ,
      8 * B.action q ≤ Gamma P q * t →
      ‖(B.K q : ℂ)^2 * (t^(3/2:ℝ) • movingCut (modeMultiplier B k) P q x t -
        fourierLead (modeMultiplier B k q x 0))‖ ≤ η / level k := by
  let g := ‖projection B.a 0‖
  have hg : 0 ≤ g := norm_nonneg _
  let δ := η / (g + 1)
  have hδ : 0 < δ := div_pos hη (by linarith)
  have hu := vertical_family_uniform B hP (unitSource B.a) (analytic_unitSource B)
    (fun N _ hz => unitSource_path B.well_pos N hz) δ hδ
  filter_upwards [hu] with q hq k x hx t ht
  let c := modeSource B.a k 0
  have hc : c ≠ 0 := modeSource_zero_ne B.well_pos k
  have hs : modeSource B.a k = fun z => c * unitSource B.a k z := by
    funext z
    change _ = c * (_ / c)
    field_simp
  have hn : ‖c‖ = g / level k := by
    change ‖modeSource B.a k 0‖ = _
    rw [modeSource_zero B.well_pos, norm_mul]
    simp only [modeWeight, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
      abs_neg, abs_one, one_pow, abs_of_pos (show 0 < (k:ℝ)+1 by positivity)]
    change 1 / level k * g = _
    ring
  change ‖cutError B P q x t (modeSource B.a k)‖ ≤ _
  rw [hs, cutError_mul, norm_mul, hn]
  calc
    _ ≤ (g / level k) * δ := mul_le_mul_of_nonneg_left (hq k x hx t ht).le
      (div_nonneg hg (level_pos k).le)
    _ ≤ η / level k := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (level_pos k)]
      dsimp [δ]
      rw [← mul_div_assoc, div_le_iff₀ (show 0 < g+1 by linarith)]
      nlinarith

def groundTailScale (B : Barrier) (q t : ℝ) : ℝ :=
  B.tailNorm B.boxedSource q * t^(-(3/2):ℝ)

/-- Norm in the well of the exact orbital minus its exact first pole and its
leading threshold vector. -/
def modeWaveError (B : Barrier) (P : ℝ → ℂ) (q t : ℝ) (k : ℕ) : ℝ :=
  errorNorm B.a (halfLineUnitaryEvolution B q t (modeVector B k) : ℝ → ℂ)
    (fun x => mainTerm B P (modeMomentumSource B k) (modeMultiplier B k) q x t)

theorem uniform_orbital_window (B : Barrier) {P : ℝ → ℂ} (hP : B.GroundPole P) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ t, InWindow B P q t → ∀ k : ℕ,
      modeWaveError B P q t k ≤ groundTailScale B q t * (ε / level k + ε * level k^3) := by
  have hj : 0 < ‖overlap B.a 0‖ := (overlap_zero_pos B.well_pos).trans_le (Complex.re_le_norm _)
  obtain ⟨c, hc, hcq⟩ := tail_lower B (J := B.boxedSource) hj tendsto_const_nhds
  intro ε hε
  let η := ε*c/Real.sqrt B.a
  have ha := B.well_pos
  have hs := Real.sqrt_pos.mpr ha
  have hη : 0 < η := div_pos (mul_pos hε hc) hs
  filter_upwards [mode_cut_compare B hP hη, mode_horizontal_small B hP hη, hcq,
    mode_contour B hP, window_pos_eventually B hP, B.K_top.eventually_gt_atTop 0]
    with q hcut hhor hd hrep htpos hK
  intro t ht k
  let K := B.K q
  let T := t^(3/2:ℝ)
  let n := level k
  have hK' : 0 < K := hK
  have hT : 0 < T := Real.rpow_pos_of_pos (htpos t ht) _
  have hn : 0 < n := level_pos k
  have hdv := mul_pos (sq_pos_of_pos hK') hT
  have hinv : t^(-(3/2):ℝ) = T⁻¹ := Real.rpow_neg (htpos t ht).le _
  let M := fun x => mainTerm B P (modeMomentumSource B k) (modeMultiplier B k) q x t
  have heq : modeWaveError B P q t k = errorNorm B.a (fun x => modeGreen B k q x t) M := by
    unfold modeWaveError errorNorm
    rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le]
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards [mode_evolution_eq_green B k q t] with x hx
    rw [hx]
  have point (x : ℝ) (hx : x ∈ Ioo 0 B.a) :
      ‖modeGreen B k q x t - M x‖ ≤ (η/n + η*n^3)/(K^2*T) := by
    let V := movingCut (modeMultiplier B k) P q x t
    let H := MovingContour.horizontal (B.stripSource q x (modeSource B.a k)) (2*Gamma P q) t
    let L := fourierLead (modeMultiplier B k q x 0)
    have hv := hcut k x ⟨hx.1.le,hx.2.le⟩ t ht.1
    rw [norm_mul,norm_pow,Complex.norm_of_nonneg hK.le] at hv
    change K^2 * ‖T • V - L‖ ≤ η/n at hv
    have hh : K^2*T*‖H‖ ≤ η*n^3 := hhor k x ⟨hx.1.le,hx.2.le⟩ t ht
    have hdist : T*‖V-T⁻¹ • L‖ = ‖T • V-L‖ := by
      calc
        _ = ‖T • (V-T⁻¹ • L)‖ := by rw [norm_smul, Real.norm_of_nonneg hT.le]
        _ = _ := by rw [smul_sub,smul_smul,mul_inv_cancel₀ hT.ne',one_smul]
    rw [le_div_iff₀ hdv, hrep k t (htpos t ht).le x]
    dsimp only [M, mainTerm]
    rw [hinv]
    change ‖_+V+H-(_+T⁻¹ • L)‖*_≤_
    rw [show poleTerm B P (modeMomentumSource B k) q x t + V + H -
      (poleTerm B P (modeMomentumSource B k) q x t + T⁻¹ • L) = (V-T⁻¹ • L)+H by abel]
    have htri := mul_le_mul_of_nonneg_right (norm_add_le (V-T⁻¹ • L) H) hdv.le
    nlinarith only [htri, hh, mul_le_mul_of_nonneg_left hdist.le (sq_nonneg K), hv]
  rw [heq]
  have hscale : c/(K^2*T) ≤ groundTailScale B q t := by
    unfold groundTailScale
    rw [hinv, div_le_iff₀' hdv]
    calc
      c ≤ K^2 * B.tailNorm B.boxedSource q := hd
      _ = _ := by field_simp
  calc
    _ ≤ Real.sqrt B.a * ((η/n + η*n^3)/(K^2*T)) :=
      well_norm_le ha (by positivity) point
    _ = (c/(K^2*T)) * (ε/n + ε*n^3) := by dsimp only [η]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)

/-- Absolute convergence and the uniform epsilon form of the weighted wave
estimate. The physical Fermi-Dirac sequence may have infinite support. -/
theorem weighted_window_estimate (B : Barrier) {P : ℝ → ℂ} (hP : B.GroundPole P)
    {w : ℕ → ℝ} (hw : IsOccupation w) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ t, InWindow B P q t →
      Summable (fun k => w k * modeWaveError B P q t k ^ 2) ∧
      (∑' k, w k * modeWaveError B P q t k ^ 2) ≤
        ε * (groundTailScale B q t ^ 2 * thresholdMass w) := by
  exact weighted_window_of_uniform_orbitals hw (modeWaveError B P) (groundTailScale B)
    (fun _ _ _ => Real.sqrt_nonneg _) (uniform_orbital_window B hP)

def weightedWaveError (B : Barrier) (P : ℝ → ℂ) (w : ℕ → ℝ) (q t : ℝ) : ℝ :=
  ∑' k, w k * modeWaveError B P q t k ^ 2

def thresholdNumber (B : Barrier) (w : ℕ → ℝ) (q t : ℝ) : ℝ :=
  groundTailScale B q t ^ 2 * thresholdMass w

/-- The physical time window is nonempty and its statistical normalization
is strictly positive throughout, eventually in height. -/
theorem weighted_window_domain (B : Barrier) {P : ℝ → ℂ} (hP : B.GroundPole P)
    {w : ℕ → ℝ} (hw : IsOccupation w) :
    ∀ᶠ q in atTop, (∃ t, InWindow B P q t) ∧
      ∀ t, InWindow B P q t → 0 < thresholdNumber B w q t := by
  have hj : 0 < ‖overlap B.a 0‖ := (overlap_zero_pos B.well_pos).trans_le (Complex.re_le_norm _)
  obtain ⟨c,hc,hlo⟩ := tail_lower B (J := B.boxedSource) hj tendsto_const_nhds
  filter_upwards [width_pos_eventually B hP, B.action_top.eventually_gt_atTop 0,
    window_pos_eventually B hP,hlo] with q hγ ha htime htail
  constructor
  · refine ⟨8 * B.action q / Gamma P q, ?_⟩
    unfold InWindow
    rw [show Gamma P q * (8 * B.action q / Gamma P q) = 8*B.action q by field_simp]
    exact ⟨le_rfl, by linarith⟩
  · intro t ht
    have hd := pos_of_mul_pos_right (hc.trans_le htail) (sq_nonneg _)
    exact mul_pos (sq_pos_of_pos (mul_pos hd (Real.rpow_pos_of_pos (htime t ht) _)))
      hw.thresholdMass_pos

theorem weighted_window_wave (B : Barrier) {P : ℝ → ℂ} (hP : B.GroundPole P)
    {w : ℕ → ℝ} (hw : IsOccupation w) :
    Tendsto (windowSup (InWindow B P) (weightedWaveError B P w) (thresholdNumber B w))
      atTop (𝓝 0) := by
  apply (sup_of_estimate (W := InWindow B P) (E := weightedWaveError B P w)
    (N := thresholdNumber B w) _ _ _).2
  · exact Eventually.of_forall fun _ _ _ => tsum_nonneg fun k => mul_nonneg (hw.nonneg k) (sq_nonneg _)
  · exact Eventually.of_forall fun _ _ _ => mul_nonneg (sq_nonneg _) hw.thresholdMass_pos.le
  · intro ε hε
    filter_upwards [weighted_window_estimate B hP hw ε hε] with q hq t ht
    exact (hq t ht).2

theorem fermi_dirac_window_wave (B : Barrier) {β μ g : ℝ} (hβ : 0 < β) (hg : 0 < g) :
    ∃ P : ℝ → ℂ, B.GroundPole P ∧
      let w := fermiDirac β μ (freq B.a ^ 2) g
      Tendsto (windowSup (InWindow B P) (weightedWaveError B P w) (thresholdNumber B w))
        atTop (𝓝 0) := by
  obtain ⟨P,hP⟩ := B.exists_ground_pole
  exact ⟨P,hP,weighted_window_wave B hP
    (fermiDirac_isOccupation hβ (sq_pos_of_pos (freq_pos B.well_pos)) hg)⟩

theorem filled_window_wave (B : Barrier) {N : ℕ} (hN : 0 < N) :
    ∃ P : ℝ → ℂ, B.GroundPole P ∧
      Tendsto (windowSup (InWindow B P) (weightedWaveError B P (filled N))
        (thresholdNumber B (filled N))) atTop (𝓝 0) := by
  obtain ⟨P,hP⟩ := B.exists_ground_pole
  exact ⟨P,hP,weighted_window_wave B hP (filled_isOccupation hN)⟩

end ABCFormal.FermiGas
end

/-! ## Expected particle number -/
noncomputable section
namespace ABCFormal.FermiGas
open Complex Set Filter MeasureTheory ProfileBox ProfileEndpoint ProfileModel ProfileModel.Barrier
open MovingEvolution MovingWindow MovingProbabilityWindow
open scoped Topology Interval

def exactModeNorm (B : Barrier) (q t : ℝ) (k : ℕ) :=
  Real.sqrt (wellProbability B.a (halfLineUnitaryEvolution B q t (modeVector B k)))

def leadingModeNorm (B : Barrier) (P : ℝ→ℂ) (q t : ℝ) (k : ℕ) :=
  Real.sqrt (wellProbability B.a (fun x =>
    mainTerm B P (modeMomentumSource B k) (modeMultiplier B k) q x t))

/-- The diagonal one-body number on the well after exact unitary evolution. -/
def meanWellNumber (B : Barrier) (w : ℕ→ℝ) (q t : ℝ) :=
  ∑' k, w k * exactModeNorm B q t k ^ 2

def leadingWellNumber (B : Barrier) (P : ℝ→ℂ) (w : ℕ→ℝ) (q t : ℝ) :=
  ∑' k, w k * leadingModeNorm B P q t k ^ 2

private theorem restricted_norm {a : ℝ} (ha : 0≤a) {f : ℝ→ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 a))) :
    Real.sqrt (wellProbability a f) = ‖hf.toLp f‖ := by
  let μ := volume.restrict (Ioc 0 a)
  have hi : @inner ℂ (Lp ℂ 2 μ) _ (hf.toLp f) (hf.toLp f) =
      ((∫ x, ‖f x‖^2 ∂μ : ℝ):ℂ) := by
    rw [L2.inner_def, ←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx,RCLike.inner_apply']
    exact (Complex.normSq_eq_norm_sq (f x) ▸ Complex.normSq_eq_conj_mul_self).symm
  have h := norm_sq_eq_re_inner (𝕜:=ℂ) (hf.toLp f)
  rw [hi] at h
  change ‖hf.toLp f‖^2=(∫ x, ‖f x‖^2 ∂μ) at h
  rw [wellProbability,intervalIntegral.integral_of_le ha,←h,Real.sqrt_sq (norm_nonneg _)]

theorem well_norm_difference {a : ℝ} (ha : 0≤a) {u v : ℝ→ℂ}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 a))) (hv : MemLp v 2 (volume.restrict (Ioc 0 a))) :
    |Real.sqrt (wellProbability a u)-Real.sqrt (wellProbability a v)| ≤ errorNorm a u v := by
  change |Real.sqrt (wellProbability a u)-Real.sqrt (wellProbability a v)| ≤
    Real.sqrt (wellProbability a (u-v))
  rw [restricted_norm ha hu,restricted_norm ha hv,restricted_norm ha (hu.sub hv), MemLp.toLp_sub]
  exact abs_norm_sub_norm_le ..

theorem exactMode_memLp (B : Barrier) (q t : ℝ) (k : ℕ) :
    MemLp (halfLineUnitaryEvolution B q t (modeVector B k) : ℝ→ℂ) 2
      (volume.restrict (Ioc 0 B.a)) := by
  rw [←well_restrict B.a]
  exact (Lp.memLp _).mono_measure Measure.restrict_le_self

theorem exactModeNorm_le_one (B : Barrier) (q t : ℝ) (k : ℕ) :
    exactModeNorm B q t k ≤ 1 := by
  let u := halfLineUnitaryEvolution B q t (modeVector B k)
  have hm : volume.restrict (Ioc 0 B.a) ≤ Twilight.halfLineMeasure := by
    rw [←well_restrict B.a]; exact Measure.restrict_le_self
  calc
    _ = (eLpNorm u 2 (volume.restrict (Ioc 0 B.a))).toReal := by
      rw [exactModeNorm, restricted_norm B.well_pos.le (exactMode_memLp B q t k), Lp.norm_toLp]
    _ ≤ (eLpNorm u 2 Twilight.halfLineMeasure).toReal :=
      ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure _ hm)
    _ = ‖u‖ := (Lp.norm_def u).symm
    _ = 1 := (halfLineUnitaryEvolution_norm B q t (modeVector B k)).trans (modeVector_norm B k)

theorem meanWellNumber_summable (B : Barrier) {w : ℕ→ℝ} (hw : IsOccupation w) (q t : ℝ) :
    Summable (fun k => w k * exactModeNorm B q t k ^ 2) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (hw.nonneg k) (sq_nonneg _)) _ hw.summable
  intro k
  have hn : 0 ≤ exactModeNorm B q t k := Real.sqrt_nonneg _
  have h := pow_le_pow_left₀ hn (exactModeNorm_le_one B q t k) 2
  simpa only [one_pow, mul_one] using mul_le_mul_of_nonneg_left h (hw.nonneg k)

private def poleCoefficient (B : Barrier) (P : ℝ→ℂ) (q t : ℝ) (k : ℕ) :=
  Complex.exp (-I*(P q)^2*t)*factor (P q) (B.spatialSlope q (P q))
    (deriv (B.wall q) (P q))*modeMomentumSource B k q (P q)

private def tailCoefficient (B : Barrier) (q t : ℝ) (k : ℕ) :=
  (t^(-(3/2):ℝ):ℝ) • ((modeWeight k:ℂ)*tailScalar B.multiplier q)

private theorem leading_pair (B : Barrier) (P : ℝ→ℂ) (q x t : ℝ) (k : ℕ) :
    mainTerm B P (modeMomentumSource B k) (modeMultiplier B k) q x t =
      poleCoefficient B P q t k*mode (P q) x+tailCoefficient B q t k*(x:ℂ) := by
  have hsource : modeMultiplier B k q x 0=(modeWeight k:ℂ)*B.multiplier q x 0 := by
    unfold modeMultiplier sourceMultiplier sourceDensity multiplier density
    rw [modeSource_zero B.well_pos]
    ring
  have linear (c z : ℂ) : fourierLead (c*z)=c*fourierLead z := by
    simp only [fourierLead,Complex.real_smul]; ring
  rw [mainTerm,hsource,linear,(B.boxed_tail_vector q).1 x]
  simp only [poleTerm,poleCoefficient,tailCoefficient,Complex.real_smul]
  ring

private theorem mode_pair_continuous (p c d : ℂ) :
    Continuous (fun x : ℝ => c * mode p x + d * (x : ℂ)) := by
  exact (continuous_const.fun_mul (continuous_mode_space p)).fun_add
    (continuous_const.fun_mul Complex.continuous_ofReal)

private theorem norm_difference (B : Barrier) (P : ℝ→ℂ) (q t : ℝ) (k : ℕ) :
    |exactModeNorm B q t k-leadingModeNorm B P q t k| ≤ modeWaveError B P q t k := by
  let u : ℝ→ℂ := halfLineUnitaryEvolution B q t (modeVector B k)
  let m := fun x => mainTerm B P (modeMomentumSource B k) (modeMultiplier B k) q x t
  have hu : MemLp u 2 (volume.restrict (Ioc 0 B.a)) := exactMode_memLp B q t k
  have hc : Continuous m := by
    have eqn : m = fun x => poleCoefficient B P q t k*mode (P q) x+tailCoefficient B q t k*(x:ℂ) :=
      funext (fun x => leading_pair B P q x t k)
    rw [eqn]
    exact mode_pair_continuous (P q) (poleCoefficient B P q t k) (tailCoefficient B q t k)
  have hm : MemLp m 2 (volume.restrict (Ioc 0 B.a)) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  exact well_norm_difference B.well_pos.le hu hm

private theorem model_summable (B : Barrier) (P : ℝ→ℂ) {w : ℕ→ℝ} (hw : IsOccupation w) (q t : ℝ)
    (herr : Summable (fun k => w k * modeWaveError B P q t k ^ 2)) :
    Summable (fun k => w k * leadingModeNorm B P q t k ^ 2) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (hw.nonneg k) (sq_nonneg _)) _
    (((meanWellNumber_summable B hw q t).add herr).mul_left (2:ℝ))
  intro k
  let u := exactModeNorm B q t k
  let m := leadingModeNorm B P q t k
  let e := modeWaveError B P q t k
  have hd : |u-m|≤e := norm_difference B P q t k
  have hm : 0≤m := Real.sqrt_nonneg _
  have hle : m ≤ u+e := by linarith only [(abs_le.mp hd).1]
  have hb : m^2 ≤ 2*(u^2+e^2) := (pow_le_pow_left₀ hm hle 2).trans (by nlinarith only [sq_nonneg (u-e)])
  change w k*m^2 ≤ 2*(w k*u^2+w k*e^2)
  exact (mul_le_mul_of_nonneg_left hb (hw.nonneg k)).trans_eq (by ring)

private theorem groundScale_pos (B : Barrier) (q : ℝ) {t : ℝ} (ht : 0<t) :
    0<groundTailScale B q t := by
  have he : 0<B.endpointWeight := div_pos (size_zero_pos B.well_pos) (by positivity)
  have hj : 0<‖B.boxedSource q 0‖ :=
    (overlap_zero_pos B.well_pos).trans_le (Complex.re_le_norm _)
  exact mul_pos (div_pos (mul_pos he hj) (sq_pos_of_pos (B.threshold_wall_pos q)))
    (Real.rpow_pos_of_pos ht _)

/-- A common positive squared Gram constant controls every model weight,
including at times when the two complex amplitudes interfere. -/
private theorem model_gram (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ q in atTop, ∀ t, InWindow B P q t → ∀ k,
      c*(groundTailScale B q t^2 / level k^2) ≤ leadingModeNorm B P q t k^2 := by
  obtain ⟨C,hC,H⟩ := MovingProbability.coercive B.well_pos
  let s := size B.a 0
  have hs : 0<s := size_zero_pos B.well_pos
  refine ⟨C/s^2, by positivity,?_⟩
  filter_upwards [hP.near.eventually H,window_pos_eventually B hP] with q Hq htpos
  intro t ht k
  let p := poleCoefficient B P q t k
  let d := tailCoefficient B q t k
  have ht0 := htpos t ht
  have hw : ‖(modeWeight k:ℂ)‖=1/level k := by
    simp only [level,Complex.norm_real,Real.norm_eq_abs,modeWeight,abs_div,abs_pow,abs_neg,
      abs_one,one_pow,abs_of_pos (show 0<(k:ℝ)+1 by positivity)]
  have hd : ‖d‖ = t^(-(3/2):ℝ)*(1/level k)*‖tailScalar B.multiplier q‖ := by
    simp only [d,tailCoefficient,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ht0 _),
      norm_mul,hw,mul_assoc]
  have hmass := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg d) (le_max_right ‖p‖ ‖d‖) 2) hC.le).trans (Hq p d)
  calc
    _ = C*‖d‖^2 := by
      rw [hd,groundTailScale,(B.boxed_tail_vector q).2]
      dsimp [s]
      field_simp [(size_zero_pos B.well_pos).ne',(level_pos k).ne']
    _ ≤ MovingProbability.profileMass B.a (P q) p d := hmass
    _ = _ := by
      have hp : 0≤MovingProbability.profileMass B.a (P q) p d :=
        (mul_nonneg hC.le (sq_nonneg _)).trans hmass
      simp only [leadingModeNorm,wellProbability,leading_pair,MovingProbability.profileMass,p,d] at hp ⊢
      exact (Real.sq_sqrt hp).symm

/-- The leading number has a convergent series and a positive lower bound
on the whole window. -/
theorem weighted_model_lower (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {w : ℕ→ℝ} (hw : IsOccupation w) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ q in atTop, ∀ t, InWindow B P q t →
      Summable (fun k => w k*leadingModeNorm B P q t k^2) ∧
      c*(groundTailScale B q t^2 * thresholdMass w) ≤ leadingWellNumber B P w q t ∧
      0<leadingWellNumber B P w q t := by
  obtain ⟨c,hc,H⟩ := model_gram B hP
  refine ⟨c,hc,?_⟩
  filter_upwards [H,weighted_window_estimate B hP hw 1 one_pos,window_pos_eventually B hP]
    with q hgram herr htpos
  intro t ht
  have hmodel := model_summable B P hw q t (herr t ht).1
  have h := (hw.threshold_summable.mul_left (c*groundTailScale B q t^2)).tsum_le_tsum
    (g:=fun k => w k*leadingModeNorm B P q t k^2) (fun k => by
      calc _ = w k*(c*(groundTailScale B q t^2/level k^2)) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (hgram t ht k) (hw.nonneg k)) hmodel
  rw [tsum_mul_left] at h
  have hm : c*(groundTailScale B q t^2 * thresholdMass w) ≤ leadingWellNumber B P w q t := by
    simpa only [mul_assoc,thresholdMass,leadingWellNumber] using h
  exact ⟨hmodel,hm,(mul_pos hc (mul_pos (sq_pos_of_pos (groundScale_pos B q (htpos t ht)))
    hw.thresholdMass_pos)).trans_le hm⟩

/-- The relative error of the mean number on the window, stated directly:
for every `ε > 0` and all sufficiently large heights, the exact number differs
from its two-term model by at most `ε` times the model at every time of the
window. `weighted_window_number` restates this bound with a supremum. -/
theorem weighted_window_number_estimate (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {w : ℕ→ℝ} (hw : IsOccupation w) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ t, InWindow B P q t →
      |meanWellNumber B w q t-leadingWellNumber B P w q t| ≤ ε*leadingWellNumber B P w q t := by
  obtain ⟨c,hc,H⟩ := weighted_model_lower B hP hw
  have hd := (H.and (weighted_window_estimate B hP hw 1 one_pos)).mono (fun q hq t ht =>
    show (∀ k, 0≤exactModeNorm B q t k ∧ 0≤leadingModeNorm B P q t k ∧
      |exactModeNorm B q t k-leadingModeNorm B P q t k|≤modeWaveError B P q t k) ∧
      Summable (fun k => w k*exactModeNorm B q t k^2) ∧
      Summable (fun k => w k*leadingModeNorm B P q t k^2) ∧
      Summable (fun k => w k*modeWaveError B P q t k^2) ∧ 0<leadingWellNumber B P w q t from
      ⟨fun k => ⟨Real.sqrt_nonneg _,Real.sqrt_nonneg _,norm_difference B P q t k⟩,
        meanWellNumber_summable B hw q t,(hq.1 t ht).1,(hq.2 t ht).1,(hq.1 t ht).2.2⟩)
  have h := weighted_probability_window (I:=InWindow B P) hw (exactModeNorm B) (leadingModeNorm B P)
    (modeWaveError B P) hd (by
      intro η hη
      filter_upwards [H,weighted_window_estimate B hP hw (η*c) (mul_pos hη hc)] with q hq he t ht
      calc _ ≤ (η*c)*(groundTailScale B q t^2*thresholdMass w) := (he t ht).2
           _ = η*(c*(groundTailScale B q t^2*thresholdMass w)) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (hq t ht).2.1 hη.le)
  intro ε hε
  filter_upwards [h ε hε,H] with q hq hg t ht
  exact ((div_lt_iff₀ (hg t ht).2.2).mp (hq t ht)).le

theorem weighted_window_number (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {w : ℕ→ℝ} (hw : IsOccupation w) :
    Tendsto (windowSup (InWindow B P) (fun q t => |meanWellNumber B w q t-leadingWellNumber B P w q t|)
      (leadingWellNumber B P w)) atTop (𝓝 0) := by
  obtain ⟨_,_,H⟩ := weighted_model_lower B hP hw
  apply (sup_of_estimate (W:=InWindow B P)
    (E:=fun q t => |meanWellNumber B w q t-leadingWellNumber B P w q t|)
    (N:=leadingWellNumber B P w) (Eventually.of_forall (fun _ _ _ => abs_nonneg _))
    (H.mono (fun _ hq t ht => (hq t ht).2.2.le)) ?_).2
  exact weighted_window_number_estimate B hP hw

theorem fermi_dirac_window_number (B : Barrier) {β μ g : ℝ} (hβ : 0<β) (hg : 0<g) :
    ∃ P : ℝ→ℂ, B.GroundPole P ∧
      let w := fermiDirac β μ (freq B.a^2) g
      Tendsto (windowSup (InWindow B P)
        (fun q t => |meanWellNumber B w q t-leadingWellNumber B P w q t|)
        (leadingWellNumber B P w)) atTop (𝓝 0) := by
  obtain ⟨P,hP⟩ := B.exists_ground_pole
  exact ⟨P,hP,weighted_window_number B hP
    (fermiDirac_isOccupation hβ (sq_pos_of_pos (freq_pos B.well_pos)) hg)⟩

end ABCFormal.FermiGas
end

/-! ## Fixed-height tail -/
noncomputable section
namespace ABCFormal.FermiGas
open Complex Set Filter MeasureTheory ProfileModel ProfileModel.Barrier ProfileBox
open ProfileTransfer ProfileBasis ProfileEndpoint MovingBottom MovingWindow MovingEvolution MovingProbabilityWindow
open scoped Topology Interval

private theorem fixed_inverse (B : Barrier) (q : ℝ) :
    let Δ := delta (neumann B.finite q) (dirichlet B.finite q) B.a B.d
    ∃ d C : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < C ∧ ∀ z : ℂ,
      0 ≤ z.re → |z.im| ≤ d → Δ z ≠ 0 ∧ ‖(Δ z)⁻¹‖ ≤ C := by
  intro Δ
  let f := neumann B.finite q
  let g := dirichlet B.finite q
  have h0 : B.jost q 0 ≠ 0 := by
    rw [B.jost_zero]
    exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  obtain ⟨P,K,hP,hK,H⟩ := high_transfer f g B.well_pos.le B.width_pos.le
    (neumann_initial B.finite q) (dirichlet_initial B.finite q)
    (profile_bounded (B.finite.scale (q^2)) B.d)
  obtain ⟨r,hr,hlo⟩ := axis_strip f g B.width_pos.le (neumann_initial B.finite q)
    (dirichlet_initial B.finite q) h0 (P^2)
  let d := min r 1
  let S := Icc 0 (P^2) ×ℂ Icc (-d) d
  have hd : 0 < d := lt_min hr one_pos
  have hn (z : ℂ) (hz : z ∈ S) : Δ z ≠ 0 :=
    hlo z hz.1 ((abs_le.mpr hz.2).trans (min_le_left ..))
  have hc : ContinuousOn (fun z => (Δ z)⁻¹) S :=
    (continuous_iff_continuousAt.mpr fun z => (delta_analytic f g B.a B.d z).continuousAt
      : Continuous Δ).continuousOn.inv₀ hn
  obtain ⟨M,hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨d,max M (K^2),hd,min_le_right ..,(sq_pos_of_pos hK).trans_le (le_max_right ..),?_⟩
  intro z hz hi
  by_cases h : z.re ≤ P^2
  · have hzS : z ∈ S := ⟨⟨hz,h⟩,abs_le.mp hi⟩
    exact ⟨hn z hzS,(hM z hzS).trans (le_max_left ..)⟩
  obtain ⟨hroot,_,hsize,him⟩ := Compact.high_energy_root hP (le_of_not_ge h)
    (hi.trans (min_le_right ..))
  let p := rootEnergy z
  have hbot : (1/K)^2 ≤ ‖Δ z‖ := by
    change _ ≤ ‖delta f g B.a B.d z‖
    rw [← hroot, ← pair, norm_mul, pow_two]
    exact mul_le_mul (H p him hsize).2 (H (-p) (by simpa using him) (by simpa using hsize)).2
      (by positivity) (norm_nonneg _)
  have hp : 0 < (1/K)^2 := by positivity
  refine ⟨norm_pos_iff.mp (hp.trans_le hbot),?_⟩
  rw [norm_inv]
  exact ((inv_anti₀ hp hbot).trans_eq (by field_simp : ((1/K)^2)⁻¹ = K^2)).trans (le_max_right ..)

/-- At fixed barrier height the bound holds eventually in time, with one
constant and one starting time for every orbital and detector position. -/
theorem fixed_scaled_majorant (B : Barrier) (q : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in atTop, ∀ k : ℕ, ∀ x ∈ Icc 0 B.a,
      ‖t^(3/2:ℝ) • modeGreen B k q x t‖ ≤ K * level k^3 := by
  obtain ⟨d,C,hd,hd1,hC,hinv⟩ := fixed_inverse B q
  obtain ⟨R,A,hR,hA,hsource⟩ := modeSource_strip_bound B
  obtain ⟨_,U,_,_,hU,hfree⟩ := free_factors B 1
  let Δ := delta (neumann B.finite q) (dirichlet B.finite q) B.a B.d
  let D := U*A*C/Real.pi
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hI := (majorant_integrable (zero_lt_one.trans_le hR)).const_mul D
  have hlim : Tendsto (fun E => D*majorant R E) atTop (𝓝 0) := by
    apply (show Tendsto (fun E : ℝ => D*E^(-(3/2):ℝ)) atTop (𝓝 0) by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).const_mul D).congr'
    filter_upwards [eventually_gt_atTop R] with E hE
    simp [majorant,not_le.mpr hE]
  let M := ‖rootEnergy (-I)‖*D
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) hD
  obtain ⟨K,hK,hall⟩ := ProfileDetector.uniform_scaled_bound hd hM hI hlim
  refine ⟨K,hK,?_⟩
  filter_upwards [hall] with t htime k x hx
  let m := level k ^ 3
  have hm : 0 < m := pow_pos (level_pos k) _
  let J := modeSource B.a k
  let A' := fun z => B.sourceMultiplier q x J z / (m:ℂ)
  let ρ := fun z => rootEnergy z * A' z
  let F := fun s : ℝ => rootEnergy (-I)*A' (((-s:ℝ):ℂ)*I)
  let S := Ici 0 ×ℂ Icc (-d) 0
  have him {z : ℂ} (hz : z ∈ S) : |z.im| ≤ d := by
    rw [abs_of_nonpos hz.2.2]
    linarith [hz.2.1]
  have hA' {z : ℂ} (hz : z ∈ S) : AnalyticAt ℂ A' z := by
    exact ((((Square.well_analytic 0 x z).mul (modeSource_analytic k B.well_pos.le z)).div
      (analyticAt_const.mul (delta_analytic _ _ _ _ z))
      (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (hinv z hz.1 (him hz)).1)).div
        analyticAt_const (ofReal_ne_zero.mpr hm.ne'))
  have hc : ContinuousOn ρ S := fun z hz =>
    ((rootEnergy_regular hz.1).mul (hA' hz).continuousAt).continuousWithinAt
  have hdiff : DifferentiableOn ℂ ρ (Ioi 0 ×ℂ Ioo (-d) 0) := by
    intro z hz
    have hzs : z ∈ S := ⟨(show 0<z.re from hz.1).le,hz.2.1.le,hz.2.2.le⟩
    exact ((differentiableAt_id.cpow_const (c:=(1/2:ℂ)) (Or.inl hz.1)).mul
      (hA' hzs).differentiableAt).differentiableWithinAt
  have hzJ (z : ℂ) (hz : z ∈ S) : ‖J z‖/m ≤ A*majorant R z.re := by
    rw [div_le_iff₀ hm]
    convert hsource k z hz.1 ((him hz).trans hd1) using 1
    dsimp [J,m,level]
    ring
  have hlin (u : ℂ) (z : ℂ) : u*A' z =
      (u*Square.well 0 x z)*(J z/(m:ℂ))*(Δ z)⁻¹/(Real.pi:ℂ) := by
    dsimp only [A',sourceMultiplier,sourceDensity,Δ]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hprod (z u : ℂ) (hz : z ∈ S) (hfree' : ‖u*Square.well 0 x z‖ ≤ U) :
      ‖u*A' z‖ ≤ D*majorant R z.re := by
    have hma : 0 ≤ majorant R z.re := by
      unfold majorant
      split
      · exact zero_le_one
      · exact Real.rpow_nonneg hz.1 _
    rw [hlin, norm_div, norm_mul, norm_mul, norm_div, Complex.norm_of_nonneg hm.le,
      Complex.norm_of_nonneg Real.pi_pos.le]
    have hu := (norm_nonneg _).trans hfree'
    calc
      _ ≤ U*(A*majorant R z.re)*C/Real.pi := div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul hfree' (hzJ z hz) (by positivity) hu) (hinv z hz.1 (him hz)).2
          (norm_nonneg _) (by positivity)) Real.pi_pos.le
      _ = _ := by dsimp [D]; ring
  have hseg (s : ℝ) (hs : s ∈ Icc 0 d) : (((-s:ℝ):ℂ)*I) ∈ S := by
    change 0 ≤ (((-s:ℝ):ℂ)*I).re ∧ -d ≤ (((-s:ℝ):ℂ)*I).im ∧ (((-s:ℝ):ℂ)*I).im ≤ 0
    simpa using (show 0 ≤ (0:ℝ) ∧ -d ≤ -s ∧ -s ≤ 0 from
      ⟨le_rfl,neg_le_neg hs.2,neg_nonpos.mpr hs.1⟩)
  have hF (s : ℝ) (hs : s ∈ Icc 0 d) : ‖F s‖ ≤ M := by
    let z := (((-s:ℝ):ℂ)*I)
    have hz : z ∈ S := hseg s hs
    have hzre : z.re = 0 := by simp [z]
    have hfr := (hfree z hz.1 ((him hz).trans hd1) x hx).2.1
    have hb := hprod z 1 hz (by simpa using hfr)
    simp only [one_mul,hzre,majorant,ite_eq_left (zero_le_one.trans hR),mul_one] at hb
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have hedge (s : ℝ) (hs : s ∈ Icc 0 d) : ρ (((-s:ℝ):ℂ)*I) = (Real.sqrt s:ℂ)*F s := by
    dsimp only [ρ,F]
    rw [rootEnergy_rotated s hs.1,mul_assoc]
  have hbound (E : ℝ) (hE : 0 ≤ E) (y : ℝ) (hy : y ∈ Icc (-d) 0) :
      ‖ρ ((E:ℂ)+(y:ℂ)*I)‖ ≤ D*majorant R E := by
    let z := (E:ℂ)+(y:ℂ)*I
    have hz : z ∈ S := by change 0 ≤ z.re ∧ -d ≤ z.im ∧ z.im ≤ 0; simpa [z] using And.intro hE hy
    simpa [ρ,z] using hprod z (rootEnergy z) hz (hfree z hz.1 ((him hz).trans hd1) x hx).1
  have H := htime ρ F hc hdiff hF hedge hbound
  have hfourier : modeGreen B k q x t = (m:ℂ)*fullFourier ρ t := by
    unfold modeGreen fullFourier
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro E _
    dsimp only [ρ,A',J,stripSource]
    field_simp [ofReal_ne_zero.mpr hm.ne']
  rw [hfourier,show t^(3/2:ℝ) • ((m:ℂ)*fullFourier ρ t) =
    (m:ℂ)*(t^(3/2:ℝ) • fullFourier ρ t) by simp [Complex.real_smul]; ring,
    norm_mul,Complex.norm_of_nonneg hm.le]
  exact (mul_le_mul_of_nonneg_left H hm.le).trans_eq (mul_comm _ _)

private theorem wellNorm_const_smul (a : ℝ) (f : ℝ → ℂ) (c : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (wellProbability a (fun x => c • f x)) = c * Real.sqrt (wellProbability a f) := by
  simp only [wellProbability,norm_smul,Real.norm_of_nonneg hc,mul_pow,
    intervalIntegral.integral_const_mul,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

private theorem mode_threshold_norm (B : Barrier) (q : ℝ) (k : ℕ) :
    Real.sqrt (wellProbability B.a (fun x => fourierLead (modeMultiplier B k q x 0))) =
      B.tailNorm B.boxedSource q / level k := by
  have he (x : ℝ) : fourierLead (modeMultiplier B k q x 0) =
      (modeWeight k:ℂ)*fourierLead (B.multiplier q x 0) := by
    simp only [modeMultiplier,sourceMultiplier,sourceDensity,multiplier,density,fourierLead,
      Complex.real_smul,modeSource_zero B.well_pos]
    ring
  have hn : ‖(modeWeight k : ℂ)‖ = 1/level k := by
    simp only [modeWeight,level,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_pow,
      abs_neg,abs_one,one_pow,abs_of_pos (show 0 < (k:ℝ)+1 by positivity)]
  simp only [wellProbability,he,norm_mul,mul_pow,intervalIntegral.integral_const_mul,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),B.boxed_tail_is_jump_norm q]
  rw [hn]
  ring

/-- The squared sums use the difference of the two well vectors, including
their relative complex phase. -/
def fixedModeError (B : Barrier) (q t : ℝ) (k : ℕ) : ℝ :=
  errorNorm B.a
    (fun x => t^(3/2:ℝ) • (halfLineUnitaryEvolution B q t (modeVector B k) : ℝ→ℂ) x)
    (fun x => fourierLead (modeMultiplier B k q x 0))

private theorem fixed_error_green (B : Barrier) (q t : ℝ) (k : ℕ) :
    fixedModeError B q t k = errorNorm B.a
      (fun x => t^(3/2:ℝ) • modeGreen B k q x t)
      (fun x => fourierLead (modeMultiplier B k q x 0)) := by
  unfold fixedModeError errorNorm
  rw [intervalIntegral.integral_of_le B.well_pos.le,intervalIntegral.integral_of_le B.well_pos.le]
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [mode_evolution_eq_green B k q t] with x hx
  rw [hx]

theorem fixed_mode_strong (B : Barrier) (q : ℝ) (k : ℕ) :
    Tendsto (fun t : ℝ => fixedModeError B q t k) atTop (𝓝 0) := by
  have h0 : B.jost q 0 ≠ 0 := by
    rw [B.jost_zero]; exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  simp_rw [fixed_error_green]
  exact ProfileDetector.source_strong_L2 (neumann B.finite q) (dirichlet B.finite q)
    B.well_pos.le B.width_pos.le (neumann_initial B.finite q) (dirichlet_initial B.finite q)
    (B.finite.scale (q^2)) h0 (fun z _ => modeSource_analytic k B.well_pos.le z)
    (modeSource_high k B.well_pos)

/-- Tannery's theorem at fixed height, applied to the full squared spatial
error. The common Fourier bound also bounds its pointwise threshold limit. -/
theorem weighted_fixed_height_wave (B : Barrier) (q : ℝ) {w : ℕ→ℝ} (hw : IsOccupation w) :
    Tendsto (fun t : ℝ => ∑' k, w k * fixedModeError B q t k^2) atTop (𝓝 0) := by
  obtain ⟨K,hK,hm⟩ := fixed_scaled_majorant B q
  let C := Real.sqrt B.a * (2*K)
  have h0 : B.jost q 0 ≠ 0 := by
    rw [B.jost_zero]; exact ofReal_ne_zero.mpr (B.threshold_wall_pos q).ne'
  have hlead (k : ℕ) (x : ℝ) (hx : x∈Icc 0 B.a) :
      ‖fourierLead (modeMultiplier B k q x 0)‖ ≤ K*level k^3 := by
    have h := source_full_fourier (neumann B.finite q) (dirichlet B.finite q)
      B.well_pos.le B.width_pos.le (neumann_initial B.finite q) (dirichlet_initial B.finite q)
      (B.finite.scale (q^2)) h0 x (fun z _ => modeSource_analytic k B.well_pos.le z)
      (modeSource_high k B.well_pos)
    exact le_of_tendsto h.norm (hm.mono (fun t ht => ht k x hx))
  have hb : ∀ᶠ t : ℝ in atTop, ∀ k, fixedModeError B q t k ≤ C*level k^3 := by
    filter_upwards [hm] with t ht k
    rw [fixed_error_green]
    calc
      _ ≤ Real.sqrt B.a * ((2*K)*level k^3) := by
        apply well_norm_le B.well_pos (mul_nonneg (mul_nonneg (by norm_num) hK) (pow_nonneg (level_pos k).le 3))
        intro x hx
        have hx' : x∈Icc 0 B.a := ⟨hx.1.le,hx.2.le⟩
        exact (norm_sub_le ..).trans ((add_le_add (ht k x hx') (hlead k x hx')).trans_eq (by ring))
      _ = _ := by dsimp [C]; ring
  have H := tendsto_tsum_of_dominated_convergence (hw.sixth.mul_left (C^2))
    (f:=fun (t:ℝ) (k:ℕ) => w k * fixedModeError B q t k^2) (g:=fun _ : ℕ => (0:ℝ))
    (fun k => by simpa using ((fixed_mode_strong B q k).pow 2).const_mul (w k)) (by
      filter_upwards [hb] with t ht k
      rw [Real.norm_of_nonneg (mul_nonneg (hw.nonneg k) (sq_nonneg _))]
      calc _ ≤ w k*(C*level k^3)^2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (ht k) 2) (hw.nonneg k)
           _ = _ := by ring)
  simpa using H

/-- Fixed-height single-orbital law, with the norm of the actual unitary
vector and the signed-mode threshold coefficient evaluated explicitly. -/
theorem fixed_mode_norm (B : Barrier) (q : ℝ) (k : ℕ) :
    Tendsto (fun t : ℝ => t^(3/2:ℝ)*exactModeNorm B q t k) atTop
      (𝓝 (B.tailNorm B.boxedSource q / level k)) := by
  let u := fun t => (halfLineUnitaryEvolution B q t (modeVector B k) : ℝ → ℂ)
  let v := fun x => fourierLead (modeMultiplier B k q x 0)
  have hsv : Tendsto (fun t : ℝ => errorNorm B.a (fun x => t^(3/2:ℝ) • u t x) v)
      atTop (𝓝 0) := fixed_mode_strong B q k
  have hh := B.tail_vector (A:=modeMultiplier B k) (J:=fun _ => modeSource B.a k) q (fun _ => rfl)
  have hvcont : Continuous v := by
    have he : v = fun x : ℝ => tailScalar (modeMultiplier B k) q * (x:ℂ) := funext hh
    have hlinear (c : ℂ) : Continuous (fun x : ℝ => c * (x:ℂ)) :=
      continuous_const.fun_mul continuous_ofReal
    rw [he]
    exact hlinear (tailScalar (modeMultiplier B k) q)
  have hv : MemLp v 2 (volume.restrict (Ioc 0 B.a)) :=
    (memLp_two_iff_integrable_sq_norm hvcont.aestronglyMeasurable).mpr
      ((hvcont.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hsv.eventually_lt_const hε, eventually_gt_atTop (0:ℝ)] with t ht htpos
  have h := well_norm_difference B.well_pos.le ((exactMode_memLp B q t k).const_smul (t^(3/2:ℝ))) hv
  change |Real.sqrt (wellProbability B.a (fun x => t^(3/2:ℝ) • u t x)) -
    Real.sqrt (wellProbability B.a v)| ≤ _ at h
  rw [wellNorm_const_smul B.a (u t) _ (Real.rpow_nonneg htpos.le _),
    show Real.sqrt (wellProbability B.a v) = _ from mode_threshold_norm B q k] at h
  rw [Real.dist_eq]
  exact h.trans_lt ht

/-- For any fixed height the expected well number has coefficient d₁² W.
Tannery's theorem uses the same sixth moment as the moving-window proof. -/
theorem weighted_fixed_height (B : Barrier) (q : ℝ) {w : ℕ → ℝ} (hw : IsOccupation w) :
    Tendsto (fun t : ℝ => t^3 * meanWellNumber B w q t) atTop
      (𝓝 (B.tailNorm B.boxedSource q ^ 2 * thresholdMass w)) := by
  obtain ⟨K,hK,hm⟩ := fixed_scaled_majorant B q
  let C := Real.sqrt B.a * K
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hK
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ k : ℕ,
      t^(3/2:ℝ)*exactModeNorm B q t k ≤ C*level k^3 := by
    filter_upwards [hm,eventually_gt_atTop (0:ℝ)] with t ht ht0 k
    have hpos := Real.rpow_nonneg ht0.le (3/2:ℝ)
    let u := (halfLineUnitaryEvolution B q t (modeVector B k) : ℝ → ℂ)
    have hnorm : t^(3/2:ℝ)*exactModeNorm B q t k =
        errorNorm B.a (fun x => t^(3/2:ℝ) • modeGreen B k q x t) (fun _ => 0) := by
      change t^(3/2:ℝ)*Real.sqrt (wellProbability B.a u) = _
      rw [←wellNorm_const_smul _ _ _ hpos]
      unfold errorNorm wellProbability
      rw [intervalIntegral.integral_of_le B.well_pos.le,intervalIntegral.integral_of_le B.well_pos.le]
      apply congrArg Real.sqrt
      apply integral_congr_ae
      filter_upwards [mode_evolution_eq_green B k q t] with x hx
      simp only [u,hx,sub_zero]
    rw [hnorm]
    calc
      _ ≤ Real.sqrt B.a*(K*level k^3) := well_norm_le B.well_pos
        (mul_nonneg hK (pow_nonneg (level_pos k).le _)) (fun x hx => by
          simpa only [sub_zero] using ht k x ⟨hx.1.le,hx.2.le⟩)
      _ = _ := by ring
  let d := B.tailNorm B.boxedSource q
  have hdom := tendsto_tsum_of_dominated_convergence (hw.sixth.mul_left (C^2))
    (f:=fun (t:ℝ) (k:ℕ) => w k*(t^(3/2:ℝ)*exactModeNorm B q t k)^2)
    (g:=fun k : ℕ => w k*(d/level k)^2)
    (fun k => ((fixed_mode_norm B q k).pow 2).const_mul (w k)) (by
      filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with t ht ht0 k
      have hn : 0 ≤ t^(3/2:ℝ)*exactModeNorm B q t k :=
        mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.sqrt_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (hw.nonneg k) (sq_nonneg _))]
      calc _ ≤ w k*(C*level k^3)^2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (ht k) 2) (hw.nonneg k)
           _ = _ := by ring)
  have htarget : (∑' k, w k*(d/level k)^2) = d^2*thresholdMass w := by
    unfold thresholdMass
    rw [←tsum_mul_left]
    apply tsum_congr
    intro k
    ring
  rw [htarget] at hdom
  apply hdom.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hpow : (t^(3/2:ℝ))^2=t^3 := by
    rw [←Real.rpow_mul_natCast ht.le,show (3/2:ℝ)*(2:ℕ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  unfold meanWellNumber
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [mul_pow,hpow]
  ring

end ABCFormal.FermiGas
end

/-! ## Envelope crossing -/
noncomputable section
namespace ABCFormal.FermiGas
open Filter Set Metric Complex MeasureTheory ProfileBox ProfileEndpoint ProfileModel
open ProfileModel.Barrier
open scoped Topology Interval

/-- The occupation-weighted source intensity at the energy z. -/
def sourceIntensity (a : ℝ) (w : ℕ→ℝ) (z : ℂ) : ℝ :=
  ∑' k, w k * ‖modeSource a k z‖^2

def envelopeSource (B : Barrier) (w : ℕ→ℝ) (_q : ℝ) (p : ℂ) : ℂ :=
  Real.sqrt (sourceIntensity B.a w (p^2))

private theorem intensity_nonneg {w : ℕ→ℝ} (hw : IsOccupation w) (a : ℝ) (z : ℂ) :
    0≤sourceIntensity a w z := tsum_nonneg (fun k => mul_nonneg (hw.nonneg k) (sq_nonneg _))

private theorem norm_envelopeSource (B : Barrier) (w : ℕ→ℝ) (q : ℝ) (p : ℂ) :
    ‖envelopeSource B w q p‖ = Real.sqrt (sourceIntensity B.a w (p^2)) := by
  simp [envelopeSource,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

/-- A bound uniform over all physical orbital numbers in a compact energy ball. -/
theorem modeSource_local_bound {a : ℝ} (ha : 0<a) (z₀ : ℂ) :
    ∃ C : ℝ, 0≤C ∧ ∀ z∈closedBall z₀ 1, ∀ k : ℕ, ‖modeSource a k z‖≤C := by
  let A := Real.sqrt (2/a)
  have hA : 0<A := Real.sqrt_pos.mpr (by positivity)
  let Q := closedBall z₀ 1 ×ˢ Icc (0:ℝ) a
  have hc : IsCompact Q := (isCompact_closedBall ..).prod isCompact_Icc
  obtain ⟨M,H⟩ := hc.exists_bound_of_continuousOn (CapWave.well_joint 0).1.continuousOn
  refine ⟨(max M 0)*A*a,by positivity,?_⟩
  intro z hz k
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(max M 0)*A) ?_).trans_eq
  · simp [abs_of_pos ha]
  · intro x hx
    have hx' : x ∈ Icc (0:ℝ) a := Ioc_subset_Icc_self (by simpa only [uIoc_of_le ha.le] using hx)
    have hb : ‖(boxMode a k x:ℂ)‖≤A := by
      rw [Complex.norm_real,Real.norm_eq_abs,boxMode,abs_mul,abs_of_pos hA]
      simpa using mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) hA.le
    rw [norm_mul]
    exact mul_le_mul ((H (z,x) ⟨hz,hx'⟩).trans (le_max_left ..)) hb (norm_nonneg _) (le_max_right ..)

private theorem intensity_summable {a : ℝ} (ha : 0<a) {w : ℕ→ℝ} (hw : IsOccupation w) (z : ℂ) :
    Summable (fun k => w k * ‖modeSource a k z‖^2) := by
  obtain ⟨C,_,H⟩ := modeSource_local_bound ha z
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (hw.nonneg k) (sq_nonneg _)) _ (hw.summable.mul_right (C^2))
  intro k
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (H z (mem_closedBall_self zero_le_one) k) 2) (hw.nonneg k)

theorem pole_summable (B : Barrier) (P : ℝ→ℂ) {w : ℕ→ℝ} (hw : IsOccupation w) (q : ℝ) :
    Summable (fun k => w k * B.poleNorm P (modeMomentumSource B k) q ^ 2) := by
  apply ((intensity_summable B.well_pos hw ((P q)^2)).mul_left ((B.poleWeight P q)^2)).congr
  intro k
  dsimp [poleNorm,modeMomentumSource]
  ring

/-- Continuity of the infinite thermal intensity at every energy follows by
domination on one fixed disk, independently of orbital number. -/
theorem sourceIntensity_continuous {a : ℝ} (ha : 0<a) {w : ℕ→ℝ} (hw : IsOccupation w) :
    Continuous (sourceIntensity a w) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨C,_,H⟩ := modeSource_local_bound ha z
  apply tendsto_tsum_of_dominated_convergence (hw.summable.mul_right (C^2))
  · intro k
    exact ((modeSource_analytic k ha.le z).continuousAt.norm.pow 2).tendsto.const_mul _
  · filter_upwards [closedBall_mem_nhds z (by norm_num : 0<(1:ℝ))] with y hy k
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw.nonneg k) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (H y hy k) 2) (hw.nonneg k)

theorem sourceIntensity_zero {a : ℝ} (ha : 0<a) (w : ℕ→ℝ) :
    sourceIntensity a w 0 = thresholdMass w * ‖projection a 0‖^2 := by
  rw [sourceIntensity,thresholdMass,←tsum_mul_right]
  apply tsum_congr
  intro k
  rw [modeSource_zero ha,norm_mul,mul_pow]
  simp only [modeWeight,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,level]
  have hsign : ((-1:ℝ)^k)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [hsign]
  ring

/-- The first box energy selects only the ground orbital. -/
theorem modeSource_first_energy {a : ℝ} (ha : 0<a) (k : ℕ) :
    modeSource a k ((freq a:ℂ)^2) = if k=0 then ((1/scale a:ℝ):ℂ) else 0 := by
  by_cases hk : k=0
  · simp [hk,projection_sq,overlap_at_frequency ha]
  rw [ite_eq_right hk]
  have hr : freq a < modeFreq a k := by
    change freq a < ((k:ℝ)+1)*freq a
    have hkp : 0<(k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    nlinarith [mul_pos hkp (freq_pos ha)]
  have hn : (modeFreq a k:ℂ)^2-(freq a:ℂ)^2≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (ne_of_gt (pow_lt_pow_left₀ hr (freq_pos ha).le (by decide : (2:ℕ)≠0)))
  have h := modeSource_relative ha k ((freq a:ℂ)^2)
  simp only [sub_self,zero_mul,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hn

theorem sourceIntensity_first_energy {a : ℝ} (ha : 0<a) (w : ℕ→ℝ) :
    sourceIntensity a w ((freq a:ℂ)^2) = w 0 * (1/scale a)^2 := by
  unfold sourceIntensity
  rw [tsum_eq_single 0]
  · simp [modeSource_first_energy ha,Real.norm_eq_abs,sq_abs]
  · intro k hk
    simp [modeSource_first_energy ha,hk]

theorem weighted_pole_square (B : Barrier) (P : ℝ→ℂ) {w : ℕ→ℝ} (hw : IsOccupation w) (q : ℝ) :
    (B.poleNorm P (envelopeSource B w) q)^2 =
      ∑' k, w k * (B.poleNorm P (modeMomentumSource B k) q)^2 := by
  rw [poleNorm,norm_envelopeSource,mul_pow,Real.sq_sqrt (intensity_nonneg hw ..),sourceIntensity,←tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp [poleNorm,modeMomentumSource]
  ring

theorem weighted_tail (B : Barrier) {w : ℕ→ℝ} (hw : IsOccupation w) (q : ℝ) :
    B.tailNorm (envelopeSource B w) q = B.tailNorm B.boxedSource q * Real.sqrt (thresholdMass w) := by
  have h₀ : projection B.a 0 = overlap B.a 0 := by simpa using projection_sq B.a 0
  simp only [tailNorm,boxedSource,norm_envelopeSource,zero_pow (by decide : (2:ℕ)≠0),
    sourceIntensity_zero B.well_pos,Real.sqrt_mul hw.thresholdMass_pos.le,
    Real.sqrt_sq (norm_nonneg _),h₀]
  ring

private theorem envelope_pole (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {w : ℕ→ℝ} (hw : IsOccupation w) :
    Tendsto (fun q => ‖envelopeSource B w q (P q)‖) atTop
      (𝓝 (Real.sqrt (w 0)*(1/scale B.a))) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((sourceIntensity_continuous B.well_pos hw).continuousAt.tendsto.comp (hP.near.pow 2))
  simpa only [Function.comp_def,norm_envelopeSource,sourceIntensity_first_energy B.well_pos,
    Real.sqrt_mul hw.ground_pos.le,Real.sqrt_sq (one_div_pos.mpr (scale_pos B.well_pos)).le] using h

theorem weighted_pole_limit (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {w : ℕ→ℝ} (hw : IsOccupation w) :
    Tendsto (fun q => ∑' k, w k * (B.poleNorm P (modeMomentumSource B k) q)^2) atTop (𝓝 (w 0)) := by
  have h := ((B.pole_weight_limit hP).mul (envelope_pole B hP hw)).pow 2
  have he : scale B.a*(Real.sqrt (w 0)*(1/scale B.a))=Real.sqrt (w 0) := by
    field_simp [(scale_pos B.well_pos).ne']
  rw [he,Real.sq_sqrt hw.ground_pos.le] at h
  simp_rw [←weighted_pole_square B P hw]
  exact h

private def sourceRatio (w : ℕ→ℝ) := (1/2:ℝ)*(Real.sqrt (w 0)/Real.sqrt (thresholdMass w))

private theorem sourceRatio_pos {w : ℕ→ℝ} (hw : IsOccupation w) : 0<sourceRatio w :=
  mul_pos (by norm_num) (div_pos (Real.sqrt_pos.mpr hw.ground_pos) (Real.sqrt_pos.mpr hw.thresholdMass_pos))

private theorem envelope_ratio (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {w : ℕ→ℝ} (hw : IsOccupation w) :
    Tendsto (fun q => ‖envelopeSource B w q (P q)‖/‖envelopeSource B w q 0‖) atTop (𝓝 (sourceRatio w)) := by
  have hs := scale_pos B.well_pos
  have hm := Real.sqrt_pos.mpr hw.thresholdMass_pos
  have h₀ : projection B.a 0 = overlap B.a 0 := by simpa using projection_sq B.a 0
  have hd (q : ℝ) : ‖envelopeSource B w q 0‖=Real.sqrt (thresholdMass w)*(2/scale B.a) := by
    simp only [norm_envelopeSource,zero_pow (by decide : (2:ℕ)≠0),sourceIntensity_zero B.well_pos,
      Real.sqrt_mul hw.thresholdMass_pos.le,h₀,boxed_first_moment B.well_pos,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2/scale B.a),
      Real.sqrt_sq (by positivity : 0≤2/scale B.a)]
  simp_rw [hd]
  have h := (envelope_pole B hP hw).div_const (Real.sqrt (thresholdMass w)*(2/scale B.a))
  have heq : Real.sqrt (w 0)*(1/scale B.a)/(Real.sqrt (thresholdMass w)*(2/scale B.a)) =
      sourceRatio w := by
    unfold sourceRatio
    field_simp [hs.ne',hm.ne']
  rw [heq] at h
  exact h

private theorem envelope_shift (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {w : ℕ→ℝ} (hw : IsOccupation w) :
    Tendsto (fun q => B.twilight P (envelopeSource B w) q-B.twilight P B.boxedSource q)
      atTop (𝓝 (-Real.log (statisticalFactor w))) := by
  have hg := B.source_refinement hP (envelopeSource B w) (sourceRatio_pos hw) (envelope_ratio B hP hw)
  have hb := B.source_refinement hP B.boxedSource (by norm_num : (0:ℝ)<1/2) (boxed_ratio B.well_pos hP.near)
  have ha := B.well_pos
  have hf := freq_pos ha
  have hs := scale_pos ha
  have he : 0<B.endpointWeight := div_pos (size_zero_pos ha) (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
  have ht : 0<B.shiftRatio (1/2) := by unfold shiftRatio; positivity
  have hw' := Real.sqrt_pos.mpr hw.ground_pos
  have hW := Real.sqrt_pos.mpr hw.thresholdMass_pos
  have heq : B.shiftRatio (sourceRatio w) =
      B.shiftRatio (1/2)*(Real.sqrt (w 0)/Real.sqrt (thresholdMass w)) := by
    unfold shiftRatio sourceRatio
    ring
  have hh := hg.sub hb
  rw [heq,Real.log_mul ht.ne' (div_ne_zero hw'.ne' hW.ne'),Real.log_div hw'.ne' hW.ne',
    Real.log_sqrt hw.ground_pos.le,Real.log_sqrt hw.thresholdMass_pos.le] at hh
  have hl : (2*(Real.log (B.shiftRatio (1/2))+(Real.log (w 0)/2-Real.log (thresholdMass w)/2))+3*Real.log 5)
      -(2*Real.log (B.shiftRatio (1/2))+3*Real.log 5) = -Real.log (statisticalFactor w) := by
    rw [statisticalFactor,Real.log_div hw.thresholdMass_pos.ne' hw.ground_pos.ne']
    ring
  rw [hl] at hh
  exact hh.congr (fun q => by ring)

private theorem width_constant_units (B : Barrier) :
    B.tailWidthConstant^2 * ((freq B.a)^2)^5 = Real.pi/96 := by
  have ha := B.well_pos
  have hp := Real.pi_pos
  rw [B.tail_width_constant_formula]
  unfold freq
  simp only [div_pow,mul_pow,Real.sq_sqrt (show 0≤6*Real.pi by positivity)]
  field_simp [ha.ne',hp.ne']; ring

/-- Normalize the exact late-root constant by (Γ/E₁)^5. -/
theorem fifth_power_crossing (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {w : ℕ→ℝ} (hw : IsOccupation w) :
    let X := B.twilight P (envelopeSource B w)
    Tendsto (fun q => (X q)^3*Real.exp (-X q)/(Gamma P q/(freq B.a)^2)^5) atTop
      (𝓝 (Real.pi/96*statisticalFactor w)) := by
  let J := envelopeSource B w
  let X := B.twilight P J
  let A := B.poleNorm P J
  let d := B.tailNorm J
  obtain ⟨k,hk⟩ := B.exists_capped_ground 1 zero_lt_one
  obtain ⟨_,hd⟩ := B.matched_prefactors zero_lt_one hP hk B.boxedSource (Set.mem_insert ..)
  rw [←B.tail_width_constant_formula] at hd
  have hds : Tendsto (fun q => d q/Gamma P q) atTop
      (𝓝 (B.tailWidthConstant*Real.sqrt (thresholdMass w))) := by
    apply (hd.mul_const (Real.sqrt (thresholdMass w))).congr
    intro q
    dsimp only [d,J]
    rw [weighted_tail B hw]
    ring
  have hA : Tendsto (fun q => (A q)^2) atTop (𝓝 (w 0)) := by
    simpa only [A,J,weighted_pole_square B P hw] using weighted_pole_limit B hP hw
  have H := (((hds.pow 2).div hA hw.ground_pos.ne').mul_const (((freq B.a)^2)^5))
  have hresult : ((B.tailWidthConstant*Real.sqrt (thresholdMass w))^2 / w 0)*((freq B.a)^2)^5 =
      Real.pi/96*statisticalFactor w := by
    rw [mul_pow,Real.sq_sqrt hw.thresholdMass_pos.le,←width_constant_units B,statisticalFactor]
    ring
  rw [hresult] at H
  have ha := B.well_pos
  have hf := freq_pos ha
  have hg : ∀ᶠ q in atTop, 0<Gamma P q := by
    filter_upwards [hP.width.eventually (lt_mem_nhds (show 0<4*(freq B.a)^3/B.a by positivity))] with q hq
    exact pos_of_mul_pos_right hq (sq_nonneg _)
  have hcross := (B.source_twilight hP J (sourceRatio_pos hw) (envelope_ratio B hP hw)).1
  apply H.congr'
  filter_upwards [hcross,hg,hA.eventually_ne hw.ground_pos.ne'] with q hx hg hA'
  obtain ⟨hxpos,he⟩ := (hx (X q)).2 rfl
  have hxp : 0<X q := by linarith
  change A q * Real.exp (-X q/2) = d q*(Gamma P q/X q)^(3/2:ℝ) at he
  have he' := congrArg (fun r : ℝ => r^2) he
  change (A q*Real.exp (-X q/2))^2=(d q*(Gamma P q/X q)^(3/2:ℝ))^2 at he'
  rw [mul_pow,mul_pow,←Real.rpow_mul_natCast (div_nonneg hg.le hxp.le),
    show (3/2:ℝ)*(2:ℕ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he'
  have hExp : Real.exp (-X q/2)^2=Real.exp (-X q) := by
    rw [sq,←Real.exp_add]; congr 1; ring
  rw [hExp,div_pow] at he'
  have hxmul : (A q^2*Real.exp (-X q))*(X q)^3=d q^2*Gamma P q^3 := by
    rw [he']
    field_simp [hxp.ne']
  have hEin : (X q)^3*Real.exp (-X q)=d q^2*Gamma P q^3/A q^2 := by
    apply (eq_div_iff hA').mpr
    calc _ = (A q^2*Real.exp (-X q))*(X q)^3 := by ring
         _ = _ := hxmul
  change (d q/Gamma P q)^2/A q^2*((freq B.a)^2)^5 =
    (X q)^3*Real.exp (-X q)/(Gamma P q/(freq B.a)^2)^5
  rw [hEin]
  field_simp [hg.ne',hf.ne',hA']

structure GasCrossing (B : Barrier) (P : ℝ→ℂ) (w : ℕ→ℝ) : Prop where
  unique_late : ∀ᶠ q in atTop, ∀ X : ℝ, (3<X ∧ B.poleNorm P (envelopeSource B w) q *
    Real.exp (-X/2)= B.tailNorm (envelopeSource B w) q*(Gamma P q/X)^(3/2:ℝ)) ↔
    X=B.twilight P (envelopeSource B w) q
  coefficient : Tendsto (fun q => B.twilight P (envelopeSource B w) q/B.action q) atTop (𝓝 10)
  in_window : ∀ᶠ q in atTop, MovingWindow.InWindow B P q (B.twilight P (envelopeSource B w) q/Gamma P q)
  shift : Tendsto (fun q => B.twilight P (envelopeSource B w) q-B.twilight P B.boxedSource q)
    atTop (𝓝 (-Real.log (statisticalFactor w)))
  fifth_power :
    let X := B.twilight P (envelopeSource B w)
    Tendsto (fun q => (X q)^3*Real.exp (-X q)/(Gamma P q/(freq B.a)^2)^5) atTop
      (𝓝 (Real.pi/96*statisticalFactor w))

theorem weighted_twilight (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P)
    {w : ℕ→ℝ} (hw : IsOccupation w) : GasCrossing B P w := by
  obtain ⟨hu,hc,_⟩ := B.source_twilight hP (envelopeSource B w) (sourceRatio_pos hw) (envelope_ratio B hP hw)
  exact ⟨hu,hc,MovingWindow.twilight_mem B hP hc,envelope_shift B hP hw,fifth_power_crossing B hP hw⟩

theorem filled_box_twilight (B : Barrier) {N : ℕ} (hN : 0<N) :
    ∃ P : ℝ→ℂ, B.GroundPole P ∧ GasCrossing B P (filled N) := by
  obtain ⟨P,hP⟩ := B.exists_ground_pole
  exact ⟨P,hP,weighted_twilight B hP (filled_isOccupation hN)⟩

theorem fermi_dirac_twilight (B : Barrier) {β μ g : ℝ} (hβ : 0<β) (hg : 0<g) :
    let w := fermiDirac β μ ((freq B.a)^2) g
    ∃ P : ℝ→ℂ, B.GroundPole P ∧ GasCrossing B P w ∧
      1≤statisticalFactor w ∧ statisticalFactor w≤Real.pi^2/6 := by
  obtain ⟨P,hP⟩ := B.exists_ground_pole
  have hw := fermiDirac_isOccupation (μ:=μ) hβ (sq_pos_of_pos (freq_pos B.well_pos)) hg
  exact ⟨P,hP,weighted_twilight B hP hw,hw.factor_bounds (fermiDirac_antitone hβ.le (sq_nonneg _) hg.le)⟩

end ABCFormal.FermiGas
end
