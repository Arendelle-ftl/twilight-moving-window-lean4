import ABCFormal.CappedResult
import ABCFormal.SquareGlobal
import ABCFormal.ParameterIntegral

/-! The full capped rectangular source projected on the matched regular wave
at exterior energy z. The semi-infinite cap segment has been integrated
exactly. -/
noncomputable section
namespace ABCFormal.CapWave
open Set Filter MeasureTheory Twilight Complex ABCFormal.Square
open scoped Topology Interval

private theorem scaledS (x w : ℂ) :
    energyBarrierSine x w=x*energyBarrierSine 1 (x^2*w) := by
  let k := energySqrt w
  have h := energySqrt_sq w
  have hh : (x*k)^2=x^2*w := by rw [mul_pow,show k^2=w from h]
  rw [energyBarrierSine_eq _ h,energyBarrierSine_eq _ hh]
  by_cases hx : x=0
  · simp [hx,sinhOverK]
  by_cases hk : k=0
  · change sinhOverK k x=x*sinhOverK (x*k) 1
    simp [hk,sinhOverK]
  change sinhOverK k x=x*sinhOverK (x*k) 1
  simp only [sinhOverK,ite_eq_right hk,ite_eq_right (mul_ne_zero hx hk),mul_one,mul_comm k x]
  field_simp

private theorem scaledC (x w : ℂ) :
    energyBarrierCosine x w=energyBarrierCosine 1 (x^2*w) := by
  have h := energySqrt_sq w
  have hh : (x*energySqrt w)^2=x^2*w := by rw [mul_pow,h]
  rw [energyBarrierCosine_eq _ h,energyBarrierCosine_eq _ hh,mul_one,mul_comm x]

theorem well_joint (s : ℝ) : Continuous (fun z : ℂ × ℝ => well s z.2 z.1) ∧
    Continuous (fun z : ℂ × ℝ => wellD s z.2 z.1) := by
  have cc : Continuous (fun z : ℂ × ℝ => (z.2:ℂ)^2*((s:ℂ)^2-z.1)) :=
    ((Complex.continuous_ofReal.comp continuous_snd).pow 2).mul (continuous_const.sub continuous_fst)
  have S := (continuous_iff_continuousAt.mpr fun z => (analyticAt_energyBarrierSine 1 z).continuousAt).comp cc
  have C := (continuous_iff_continuousAt.mpr fun z => (analyticAt_energyBarrierCosine 1 z).continuousAt).comp cc
  constructor
  · exact ((Complex.continuous_ofReal.comp continuous_snd).mul S).congr (fun t => (scaledS ..).symm)
  · exact C.congr (fun t => (scaledC ..).symm)

private theorem Uanalytic (s b y : ℝ) (z : ℂ) : AnalyticAt ℂ (U s b y) z :=
  ((wellD_analytic ..).mul (well_analytic ..)).add ((well_analytic ..).mul (wellD_analytic ..))
private theorem Vanalytic (s b y : ℝ) (z : ℂ) : AnalyticAt ℂ (V s b y) z :=
  ((((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)).mul (well_analytic ..))).add
    ((wellD_analytic ..).mul (wellD_analytic ..))

def capFinite (s b L a K : ℝ) (z : ℂ) :=
  (∫ y : ℝ in (0)..1, well s y z*(Real.sin (a*y):ℂ))+
  (∫ y : ℝ in (0)..L, U s b y z*((Real.sin a*Real.exp (-(K*y)):ℝ):ℂ))

def capSpectrum (s b L a K : ℝ) (z : ℂ) :=
  capFinite s b L a K z+
    ((Real.sin a*Real.exp (-(K*L)):ℝ):ℂ)*((K:ℂ)*U s b L z+V s b L z)/((K:ℂ)^2+z)

def capPointFactor (s b L x a K : ℝ) (z : ℂ) :=
  well s x z*capSpectrum s b L a K z/
    ((Real.pi:ℂ)*delta s b L z*(Real.sqrt (capNormSq a K):ℂ))

theorem capFinite_analytic (s b a K : ℝ) {L : ℝ} (hL : 0≤L) (w : ℂ) :
    AnalyticAt ℂ (capFinite s b L a K) w := by
  let i := fun z y => well s y z*(Real.sin (a*y):ℂ)
  let j := fun z y => U s b y z*((Real.sin a*Real.exp (-(K*y)):ℝ):ℂ)
  have hi : Continuous i.uncurry := (well_joint s).1.mul
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))
  have hU : Continuous (fun t : ℂ × ℝ => U s b t.2 t.1) :=
    ((well_joint b).2.mul ((continuous_iff_continuousAt.mpr (fun z => (well_analytic s 1 z).continuousAt)).comp continuous_fst)).add
      ((well_joint b).1.mul ((continuous_iff_continuousAt.mpr (fun z => (wellD_analytic s 1 z).continuousAt)).comp continuous_fst))
  have hj : Continuous j.uncurry := hU.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd).neg)))
  have aux {f : ℂ→ℝ→ℂ} {R : ℝ} (hR : 0≤R) (hc : Continuous f.uncurry)
      (ha : ∀ z y, AnalyticAt ℂ (fun t => f t y) z) :
      AnalyticAt ℂ (fun z => ∫ y : ℝ in (0)..R, f z y) w := by
    have h := analytic_parameter_integral (r:=1) (by norm_num) hR (f:=fun z y => f (z+w) y)
      (hc.comp (((continuous_subtype_val.comp continuous_fst).add continuous_const).prodMk continuous_snd))
      (fun y z _ => (ha (z+w) y).differentiableAt.comp z (differentiableAt_id.add_const w))
    have t : AnalyticAt ℂ (fun z : ℂ => z-w) w := analyticAt_id.sub analyticAt_const
    have H := (show AnalyticAt ℂ (fun z => ∫ y : ℝ in (0)..R, f (z+w) y) (w-w) by simpa using h).comp (f:=fun z : ℂ => z-w) t
    simpa only [Function.comp_def,sub_add_cancel] using H
  exact (aux (by norm_num) hi (fun _ _ => (well_analytic ..).mul analyticAt_const)).add
    (aux hL hj (fun _ _ => (Uanalytic ..).mul analyticAt_const))

theorem capSpectrum_analytic {s b L a K : ℝ} (hL : 0≤L) {z : ℂ} (h : (K:ℂ)^2+z≠0) :
    AnalyticAt ℂ (capSpectrum s b L a K) z :=
  (capFinite_analytic _ _ _ _ hL z).add
    ((analyticAt_const.mul ((analyticAt_const.mul (Uanalytic ..)).add (Vanalytic ..))).div
      (analyticAt_const.add analyticAt_id) h)

theorem U_zero_cap {b : ℝ} (hb : b≠0) (s y : ℝ) :
    U s b y 0=(capTransfer s b y:ℂ) := by
  simp only [U,well_zero,wellD_zero,mul_one,capTransfer]
  push_cast
  have hb' : h b y=Real.sinh (b*y)/b := by simp [Square.h,hb]
  rw [hb']
  push_cast
  ring

theorem capSpectrum_zero {b K : ℝ} (hb : b≠0) (hK : 0<K) (s L a : ℝ) :
    capSpectrum s b L a K 0=(capFullOverlap s b L a K:ℂ) := by
  simp only [capSpectrum,capFinite,capFullOverlap,well_zero,U_zero_cap hb,V_zero hb,
    affine_exp_overlap _ _ _ hK,add_zero]
  simp only [← Complex.ofReal_mul,intervalIntegral.integral_ofReal,Complex.ofReal_add]
  push_cast
  have hn : (K:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hK.ne'
  field_simp
  simp only [mul_assoc, mul_comm]

theorem capPointFactor_zero {b K : ℝ} (hb : b≠0) (hK : 0<K) (s L x a : ℝ) :
    capPointFactor s b L x a K 0=
      ((Square.h s x*capFullOverlap s b L a K/
        (Real.pi*(slope s b L)^2*Real.sqrt (capNormSq a K)):ℝ):ℂ) := by
  rw [capPointFactor,capSpectrum_zero hb hK,well_zero,delta_zero hb]
  push_cast
  rfl

theorem capPoint_window {s b L x a K : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L) (hK : 0<K) :
    ∃ ε : ℝ, 0<ε ∧ ∀ w : ℝ, 0<w → w≤ε →
      Tendsto (fun t : ℝ => t^(3/2:ℝ) • windowFourier (capPointFactor s b L x a K) w t) atTop
        (𝓝 (fourierLead (capPointFactor s b L x a K 0))) := by
  by_cases hn : Real.sqrt (capNormSq a K)=0
  · apply fourier_analytic_endpoint
    have hh : capPointFactor s b L x a K=fun _ => 0 := by funext; simp [capPointFactor,hn]
    rw [hh]; exact analyticAt_const
  apply fourier_analytic_endpoint
  apply ((well_analytic ..).mul (capSpectrum_analytic hL.le (by exact_mod_cast (by positivity : K^2+(0:ℝ)≠0)))).div
    ((analyticAt_const.mul (delta_analytic ..)).mul analyticAt_const)
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (by rw [delta_zero hb.ne']; exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (slope_pos hs hb hL).ne')))
    (Complex.ofReal_ne_zero.mpr hn)

theorem capPoint_lead_norm {b s L x : ℝ} (hb : 0<b) (hK : 0<capK s b) :
    ‖fourierLead (capPointFactor s b L x (capA s b) (capK s b) 0)‖ =
      |Square.tail s b L (capNumerator s L x b)| := by
  rw [capPointFactor_zero hb.ne' hK]
  have hz : ‖rootEnergy (-I)‖ = 1 := by
    unfold rootEnergy
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]
    rw [Complex.norm_cpow_real]; simp
  have hr : 0≤Real.sqrt Real.pi/2 := by positivity
  simp only [fourierLead,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hr,hz,Complex.norm_real]
  rw [← abs_of_nonneg hr,← abs_mul]
  congr 1
  unfold Square.tail capNumerator
  ring

theorem capped_first_window_endpoint {s L x : ℝ} (hs : 0≤s) (hL : 0<L) (hx : 0<x) :
    ∀ᶠ b : ℝ in atTop, let A := capPointFactor s b L x (capA s b) (capK s b)
      fourierLead (A 0)≠0 ∧ ‖fourierLead (A 0)‖=Square.tail s b L (capNumerator s L x b) ∧
      ∃ ε : ℝ, 0<ε ∧ ∀ w : ℝ, 0<w → w≤ε →
        Tendsto (fun t : ℝ => t^(3/2:ℝ) • windowFourier A w t) atTop (𝓝 (fourierLead (A 0))) := by
  have hpN : 0 < (Real.sqrt Real.pi/2)*Square.h s x*(Real.pi*Square.h s 1/(Real.pi^2+s^2))/
      (Real.pi*Real.sqrt (1/2)) := by
    have h1 := Square.h_pos hs (by norm_num : 0<(1:ℝ))
    have h2 := Square.h_pos hs hx
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),(cap_parameters_limit s).2.eventually_gt_atTop 0,
    (capNumerator_limit hL s x).eventually (Ioi_mem_nhds hpN)] with b hb hk hn
  have hpos := div_pos hn (sq_pos_of_pos (slope_pos hs hb hL))
  have h := capPoint_lead_norm (s:=s) (L:=L) (x:=x) hb hk
  rw [abs_of_pos (show 0<Square.tail s b L (capNumerator s L x b) from hpos)] at h
  exact ⟨norm_pos_iff.mp (h ▸ hpos),h,capPoint_window hs hb hL hk⟩

end ABCFormal.CapWave
