import ABCFormal.PaperOffsetCapScalar
import TwilightExtensions.BanachCauchyRectangle

/-! Holomorphic removal of the apparent preparation-energy pole of the
complete cap scalar resolvent, separately on both momentum sheets. -/
noncomputable section
namespace ABCFormal.PaperOffset.CapSolve
open Complex Filter Set MeasureTheory Twilight CapWave Square
open scoped Topology Interval

private theorem matched_columns {s b a h : ℝ} (ha : 0<a) (hh : 0<h)
    (disp : b^2-h^2=a^2+s^2) (match' : a*Real.cos a = -h*Real.sin a) (x : ℝ) :
    (a:ℂ)*well s x (E s a)=(Real.sin (a*x):ℂ) ∧
    (a:ℂ)*U s b x (E s a)=exitValue x a h ∧
    (a:ℂ)*V s b x (E s a)= -(h:ℂ)*exitValue x a h := by
  have hw := show s^2-(a^2+s^2)= -(a^2) by ring
  have hb := show b^2-(a^2+s^2)= h^2 by linarith
  have h1 : ¬ 0 ≤ -(a^2) := by nlinarith
  have h2 : -(a^2) ≠ 0 := by nlinarith
  have h3 : ¬ 0 < -(a^2) := by nlinarith
  have cr : Real.cos a = (-h*Real.sin a)/a := (eq_div_iff ha.ne').mpr (by linarith)
  have base (y : ℝ) : well s y (E s a) = ((Real.sin (a*y)/a:ℝ):ℂ) := by
    rw [E,well_real,hw]; simp [barrierSine,h2,h3,Real.sqrt_sq ha.le]
  have ds : wellD s 1 (E s a)=(((-h*Real.sin a)/a:ℝ):ℂ) := by
    rw [E,wellD_real,hw]; simp [barrierCosine,h1,Real.sqrt_sq ha.le,cr]
  have sb : well b x (E s a)=((Real.sinh (h*x)/h:ℝ):ℂ) := by
    rw [E,well_real,hb]; simp [barrierSine,hh.ne',sq_pos_of_pos hh,Real.sqrt_sq hh.le]
  have cb : wellD b x (E s a)=((Real.cosh (h*x):ℝ):ℂ) := by
    rw [E,wellD_real,hb]; simp [barrierCosine,sq_nonneg h,Real.sqrt_sq hh.le]
  have hb' : (b:ℂ)^2-E s a = (h:ℂ)^2 := by unfold E; exact_mod_cast hb
  rw [base x,U,V,hb',sb,cb,base 1,ds]
  simp only [mul_one,exitValue]
  push_cast
  have na := Complex.ofReal_ne_zero.mpr ha.ne'
  have nh := Complex.ofReal_ne_zero.mpr hh.ne'
  constructor
  · field_simp
  constructor <;> field_simp <;> rw [←Complex.cosh_sub_sinh ((h:ℂ)*(x:ℂ))] <;> ring

private theorem finite_matched {s b L a h : ℝ} (ha : 0<a) (hh : 0<h)
    (disp : b^2-h^2=a^2+s^2) (match' : a*Real.cos a = -h*Real.sin a) :
    (a:ℂ)*capFinite s b L a h (E s a) = finiteMass L a h := by
  simp only [capFinite,finiteMass,mul_add,←intervalIntegral.integral_const_mul]
  apply congrArg₂ (·+·)
  · apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [←mul_assoc,(matched_columns ha hh disp match' x).1,pow_two]
  · apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [←mul_assoc,(matched_columns ha hh disp match' x).2.1,pow_two]
    rfl

def wall (s b L : ℝ) (p : ℂ) := V s b L (p^2) - I*p*U s b L (p^2)
def amp (s b L a h : ℝ) (p : ℂ) := ((h:ℂ)+I*p)*exitValue L a h / wall s b L p
private def part (s b L a h : ℝ) (p : ℂ) :=
  amp s b L a h p * capFinite s b L a h (p^2) +
    (amp s b L a h p*U s b L (p^2) + exitValue L a h) * exitValue L a h / ((h:ℂ) - I*p)
private def top (s b L a h : ℝ) (p : ℂ) := finiteMass L a h + part s b L a h p
private def rest (s b L a h : ℝ) (p : ℂ) := B h (p^2) *
  (exitValue L a h^2/(2*(h:ℂ)) - part s b L a h p)

private theorem split_scalar (s b L a h : ℝ) (p : ℂ) :
    scalar s b L a h p=(A (E s a) (p^2)*top s b L a h p + rest s b L a h p)/
      (Real.sqrt (capNormSq a h):ℂ)^2 := by
  simp only [scalar,top,rest,part,amp,wall,D,C]
  ring

theorem wall_real_ne {s b L : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L) (t : ℝ) :
    wall s b L (t:ℂ) ≠ 0 := by
  have hd := delta_pos_real hs hb hL (sq_nonneg t)
  have nz : delta s b L ((t:ℂ)^2) ≠ 0 := by
    rw [← Complex.ofReal_pow]; intro h; rw [h] at hd; exact lt_irrefl _ hd
  exact (mul_ne_zero_iff.mp (show (V s b L ((t:ℂ)^2)-I*(t:ℂ)*U s b L ((t:ℂ)^2))*(V s b L ((t:ℂ)^2)+I*(t:ℂ)*U s b L ((t:ℂ)^2)) ≠ 0 by rwa [determinant_pair _ _ _ rfl])).1

private theorem part_analytic {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (hh : 0<h) (t : ℝ) : AnalyticAt ℂ (top s b L a h) (t:ℂ) ∧ AnalyticAt ℂ (rest s b L a h) (t:ℂ) := by
  let p := (t:ℂ)
  have sq : AnalyticAt ℂ (fun z : ℂ => z^2) p := analyticAt_id.pow 2
  have hu : AnalyticAt ℂ (U s b L) (p^2) :=
    ((wellD_analytic ..).mul (well_analytic ..)).add ((well_analytic ..).mul (wellD_analytic ..))
  have hv : AnalyticAt ℂ (V s b L) (p^2) :=
    ((((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)).mul (well_analytic ..))).add
      ((wellD_analytic ..).mul (wellD_analytic ..))
  have u := hu.comp (f:=fun z : ℂ => z^2) sq
  have v := hv.comp (f:=fun z : ℂ => z^2) sq
  have ip : AnalyticAt ℂ (fun z : ℂ => I*z) p := analyticAt_const.mul analyticAt_id
  have cf := (capFinite_analytic s b a h hL.le (p^2)).comp (f:=fun z : ℂ => z^2) sq
  have ne : (h:ℂ)-I*p≠0 := by intro eq; have := congrArg Complex.re eq; simpa [p,mul_re] using (show h=0 by simpa [p,mul_re] using this) |> hh.ne'
  have nh : (h:ℂ)^2+p^2≠0 := by
    change (h:ℂ)^2+(t:ℂ)^2 ≠ 0
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have aa : AnalyticAt ℂ (amp s b L a h) p :=
    ((analyticAt_const.add ip).mul analyticAt_const).div (v.sub (ip.mul u)) (wall_real_ne hs hb hL t)
  have pp : AnalyticAt ℂ (part s b L a h) p :=
    (aa.mul cf).add ((((aa.mul u).add analyticAt_const).mul analyticAt_const).div (analyticAt_const.sub ip) ne)
  exact ⟨analyticAt_const.add pp, (((analyticAt_const.add sq).inv nh).neg).mul (analyticAt_const.sub pp)⟩

theorem amp_matched {s b L a h : ℝ} (ha : 0<a) (hh : 0<h)
    (disp : b^2-h^2=a^2+s^2) (match' : a*Real.cos a = -h*Real.sin a)
    {p : ℂ} (atE : p^2=E s a) (hW : wall s b L p ≠ 0) : amp s b L a h p = -(a:ℂ) := by
  obtain ⟨_,u,v⟩ := matched_columns ha hh disp match' L
  apply (div_eq_iff hW).mpr
  dsimp only [wall]; rw [atE]
  linear_combination -(I*p)*u+v

private theorem matched_top {s b L a h : ℝ} (ha : 0<a) (hh : 0<h)
    (disp : b^2-h^2=a^2+s^2) (match' : a*Real.cos a = -h*Real.sin a)
    {p : ℂ} (atE : p^2=E s a) (hW : wall s b L p ≠ 0) : top s b L a h p = 0 := by
  obtain ⟨_,u,v⟩ := matched_columns ha hh disp match' L
  have aa := amp_matched ha hh disp match' atE hW
  have fa := finite_matched (L:=L) ha hh disp match'
  unfold top part
  simp only [aa,atE,neg_mul,u,neg_add_cancel,zero_mul,zero_div,add_zero,fa,add_neg_cancel]

private theorem analytic_div_const {f : ℂ → ℂ} {z : ℂ} (a : AnalyticAt ℂ f z) (k : ℂ) : AnalyticAt ℂ (fun t => f t / k) z := by
  simp only [div_eq_mul_inv]; exact a.mul analyticAt_const

theorem scalar_regularized {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (ha : 0<a) (hh : 0<h) (disp : b^2-h^2=a^2+s^2) (match' : a*Real.cos a = -h*Real.sin a)
    (t : ℝ) : ∃ M : ℂ → ℂ, AnalyticAt ℂ M (t:ℂ) ∧
      ∀ᶠ p in 𝓝 (t:ℂ), E s a-p^2≠0 → M p=scalar s b L a h p := by
  obtain ⟨atop,ar⟩ := part_analytic (a:=a) hs hb hL hh t
  by_cases he : (t:ℂ)^2=E s a
  · have nt : (t:ℂ)≠0 := by
      intro eq
      rw [eq,zero_pow (by decide : 2≠0)] at he
      have hpos : 0<a^2+s^2 := by positivity
      exact (Complex.ofReal_ne_zero.mpr hpos.ne') he.symm
    let f := top s b L a h
    have zf : f (t:ℂ)=0 := matched_top ha hh disp match' he (wall_real_ne hs hb hL t)
    let g := fun p : ℂ => -(dslope f (t:ℂ) p)/(p+(t:ℂ))
    have ag : AnalyticAt ℂ g (t:ℂ) :=
      (analyticAt_dslope_of_analyticAt atop atop).neg.div (analyticAt_id.add analyticAt_const) (by
        change (t:ℂ)+(t:ℂ) ≠ 0; intro eq; apply nt; linear_combination eq/2)
    refine ⟨fun p => (g p+rest s b L a h p)/(Real.sqrt (capNormSq a h):ℂ)^2,
      analytic_div_const (ag.add ar) _, .of_forall ?_⟩
    intro p hn
    have hp : p≠(t:ℂ) := by rintro rfl; exact hn (sub_eq_zero.mpr he.symm)
    have hm : p+(t:ℂ)≠0 := by intro eq; apply hn; rw [← he]; linear_combination (-(p-(t:ℂ)))*eq
    rw [split_scalar]
    apply congrArg (fun w : ℂ => (w+rest s b L a h p)/(Real.sqrt (capNormSq a h):ℂ)^2)
    change g p = A (E s a) (p^2)*f p
    rw [← he] at hn ⊢
    simp only [g,dslope_of_ne f hp,_root_.slope,vsub_eq_sub,zf,sub_zero,smul_eq_mul,A]
    field_simp [sub_ne_zero.mpr hp,hm,hn]; ring
  · have nz := sub_ne_zero.mpr (Ne.symm he)
    have aa : AnalyticAt ℂ (fun p => A (E s a) (p^2)) (t:ℂ) :=
      ((analyticAt_const.sub (analyticAt_id.pow 2)).inv nz)
    refine ⟨_,analytic_div_const ((aa.mul atop).add ar) ((Real.sqrt (capNormSq a h):ℂ)^2), .of_forall ?_⟩
    intro p _; exact (split_scalar s b L a h p).symm

/-- Values of the two regularized scalar sheets and their common-energy
jump. The formula includes the preparation energy and the exterior threshold. -/
theorem scalar_regularized_jump {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (ha : 0<a) (hh : 0<h) (disp : b^2-h^2=a^2+s^2) (match' : a*Real.cos a = -h*Real.sin a)
    {t : ℝ} (ht : 0≤t) :
    ∃ P M : ℂ → ℂ, AnalyticAt ℂ P (t:ℂ) ∧ AnalyticAt ℂ M (-(t:ℂ)) ∧
      (∀ᶠ p in 𝓝 (t:ℂ), E s a-p^2≠0 → P p=scalar s b L a h p) ∧
      (∀ᶠ p in 𝓝 (-(t:ℂ)), E s a-p^2≠0 → M p=scalar s b L a h p) ∧
      P t-M (-(t:ℂ))=2*(Real.pi:ℂ)*I*t*capSurvivalFactor s b L a h ((t:ℂ)^2) := by
  obtain ⟨P,hP,hPe⟩ := scalar_regularized hs hb hL ha hh disp match' t
  obtain ⟨M,hM,hMe⟩ := scalar_regularized hs hb hL ha hh disp match' (-t)
  rw [Complex.ofReal_neg] at hM hMe
  refine ⟨P,M,hP,hM,hPe,hMe,?_⟩
  let l := 𝓝[>] t
  have castL : Tendsto (fun r : ℝ => (r:ℂ)) l (𝓝 (t:ℂ)) :=
    (Complex.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds
  have neE : ∀ᶠ r : ℝ in l, E s a-(r:ℂ)^2 ≠ 0 := by
    by_cases same : E s a=(t:ℂ)^2
    · filter_upwards [self_mem_nhdsWithin (a:=t) (s:=Ioi t)] with r hr
      rw [same,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (by change t<r at hr; nlinarith))
    · exact ((tendsto_const_nhds.sub (castL.pow 2)).eventually_ne (sub_ne_zero.mpr same))
  have det (r : ℝ) : delta s b L ((r:ℂ)^2) ≠ 0 := by
    have hd := delta_pos_real hs hb hL (sq_nonneg r)
    rw [← Complex.ofReal_pow]; intro h; rw [h] at hd; exact lt_irrefl _ hd
  have hg (r : ℝ) : (h:ℂ)-I*(r:ℂ)≠0 ∧ (h:ℂ)+I*(r:ℂ)≠0 := by
    constructor <;> intro H <;> have := congrArg Complex.re H <;> apply hh.ne' <;> simpa [Complex.mul_re] using this
  have eq : (fun r : ℝ => P r-M (-(r:ℂ))) =ᶠ[l]
      fun r => 2*(Real.pi:ℂ)*I*r*capSurvivalFactor s b L a h ((r:ℂ)^2) := by
    filter_upwards [castL.eventually hPe,castL.neg.eventually hMe,neE] with r hp hm nr
    rw [hp nr,hm (by simpa only [neg_sq] using nr)]
    exact scalar_jump hh disp match' nr (hg r).1 (hg r).2 (det r)
  have denom : (h:ℂ)^2+(t:ℂ)^2≠0 := by
    rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have cf : ContinuousAt (capSurvivalFactor s b L a h) ((t:ℂ)^2) := by
    by_cases n0 : (Real.sqrt (capNormSq a h):ℂ)^2=0
    · have e0 : capSurvivalFactor s b L a h = fun _ => 0 := by funext z; simp [capSurvivalFactor,n0]
      rw [e0]; exact continuousAt_const
    · exact (((capSpectrum_analytic hL.le denom).pow 2).continuousAt).div
        (((continuousAt_const.mul (delta_analytic s b L _).continuousAt).mul continuousAt_const))
        (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (det t)) n0)
  have left := (hP.continuousAt.tendsto.comp castL).sub (hM.continuousAt.tendsto.comp castL.neg)
  have right := (castL.const_mul (2*(Real.pi:ℂ)*I)).mul (cf.tendsto.comp (castL.pow 2))
  exact tendsto_nhds_unique (left.congr' eq) right

end ABCFormal.PaperOffset.CapSolve
