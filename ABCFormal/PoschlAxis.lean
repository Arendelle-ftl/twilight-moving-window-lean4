import ABCFormal.PoschlHigh
import ABCFormal.PoschlGreen
import Twilight.EntireEnergy
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.MetricSpace.Thickening

/-! The opposite-sheet Wronskian extends holomorphically throughout the
momentum strip. This excludes a real outgoing Dirichlet zero at every
positive energy and gives a common zero-free neighborhood on a compact
energy interval. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Filter Complex
open scoped Topology ComplexConjugate

private theorem moment1_analytic_strip {g : ℝ} (hg : 0 ≤ g) {p w : ℂ}
    (hp : -(1/2:ℝ)<p.im) (hw : ‖w‖<1) : AnalyticAt ℂ (fun t => moment 1 g t w) p := by
  obtain ⟨K,hK⟩ := major_bounded hg
  have ho : IsOpen upperHalfStrip := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (fun t => moment 1 g t w) upperHalfStrip := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      ((summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=‖w‖) (by simpa using hw)).mul_left K)
      (fun n => ((differentiableOn_const _).mul (coeff_analytic_strip g n)).mul (differentiableOn_const _)) ho
    intro n t ht
    simp only [Pi.mul_apply,norm_mul,norm_pow,Complex.norm_natCast,pow_one]
    have h1 := (coeff_bound_strip hg (le_of_lt ht) n).trans (hK n)
    calc
      _ ≤ (n:ℝ)*K*‖w‖^n := by gcongr
      _ = _ := by ring
  exact hd.analyticAt (ho.mem_nhds hp)

theorem rightJostSlope_analytic_strip {g : ℝ} (hg : 0 ≤ g) (B x : ℝ) {p : ℂ}
    (hp : -(1/2:ℝ)<p.im) : AnalyticAt ℂ (fun t => rightJostSlope g B t x) p := by
  have hw : ‖(wallArgument B x:ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wallArgument_mem B x).1] using (wallArgument_mem B x).2
  change AnalyticAt ℂ (fun t => Complex.exp (I*t*x) * (I*t*moment 0 g t (wallArgument B x) +
    (2*((wallArgument B x:ℂ)-1))*moment 1 g t (wallArgument B x))) p
  simp only [moment_zero]
  exact ((Complex.differentiable_exp.analyticAt _).comp
    ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)).mul
    (((analyticAt_const.mul analyticAt_id).mul (profile_analytic_strip hg hw hp)).add
      (analyticAt_const.mul (moment1_analytic_strip hg hp hw)))

theorem opposite_jost_W_strip {g : ℝ} (hg : 0≤g) {p : ℂ} (hp : |p.im|<1/2) (B x : ℝ) :
    rightJost g B (-p) x * rightJostSlope g B p x -
      rightJostSlope g B (-p) x * rightJost g B p x = 2*I*p := by
  let G := {z:ℂ | -(1/2:ℝ)<z.im} ∩ {z:ℂ | z.im<1/2}
  let F := fun t : ℂ => rightJost g B (-t) x * rightJostSlope g B t x -
    rightJostSlope g B (-t) x * rightJost g B t x
  have ha : AnalyticOnNhd ℂ F G := by
    intro t ht
    have hneg : -(1/2:ℝ)<(-t).im := by rw [Complex.neg_im]; exact neg_lt_neg (show t.im<1/2 from ht.2)
    exact (((rightJost_analytic_strip hg B x hneg).comp analyticAt_id.neg).mul
        (rightJostSlope_analytic_strip hg B x ht.1)).sub
      (((rightJostSlope_analytic_strip hg B x hneg).comp analyticAt_id.neg).mul
        (rightJost_analytic_strip hg B x ht.1))
  have hloc : F =ᶠ[𝓝 (0:ℂ)] fun t => 2*I*t := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2)] with t ht
    exact opposite_jost_W hg (le_of_lt (by simpa using ht : ‖t‖<1/2)) B x
  exact ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const.mul analyticAt_id)
    (((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected)
    (show (0:ℂ)∈G by norm_num [G]) hloc (abs_lt.mp hp)

private theorem coeff_conj_real (g p : ℝ) (n : ℕ) :
    conj (coeff g (p:ℂ) n) = coeff g (-(p:ℂ)) n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih => simp [coeff, ih]

theorem rightJost_conj_real (g B p x : ℝ) : conj (rightJost g B (p:ℂ) x) =
    rightJost g B (-(p:ℂ)) x := by
  simp only [rightJost, profile,map_mul, ← Complex.exp_conj,Complex.conj_tsum,map_pow,
    Complex.conj_ofReal,Complex.conj_I,coeff_conj_real]
  simp only [mul_neg,neg_mul]

theorem rightJost_ne_real {g : ℝ} (hg : 0≤g) (B p x : ℝ) :
    rightJost g B (p:ℂ) x ≠ 0 := by
  rcases eq_or_ne p 0 with rfl|hp
  · simpa using rightJost_zero_ne hg B x
  intro hz
  have hm : rightJost g B (-(p:ℂ)) x=0 := by rw [←rightJost_conj_real,hz,map_zero]
  have h := opposite_jost_W_strip hg (p:=(p:ℂ)) (by simp) B x
  rw [hz,hm,zero_mul,mul_zero,sub_zero] at h
  exact (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast hp)) h.symm

theorem jost_compact_energy_strip {g : ℝ} (hg : 0≤g) (B x R : ℝ) :
    ∃ d : ℝ, 0<d ∧ ∀ z : ℂ, z.re∈Icc 0 R → |z.im|≤d →
      |(Twilight.energySqrt z).im|<1/2 ∧ rightJost g B (Twilight.energySqrt z) x≠0 ∧
        rightJost g B (-(Twilight.energySqrt z)) x≠0 := by
  let K := Complex.ofReal '' Icc 0 R
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  let S := {z : ℂ | |(Twilight.energySqrt z).im|<1/2 ∧ rightJost g B (Twilight.energySqrt z) x≠0 ∧
    rightJost g B (-(Twilight.energySqrt z)) x≠0}
  have hsub : K ⊆ interior S := by
    rintro _ ⟨e,he,rfl⟩
    have heq : Twilight.energySqrt (e:ℂ) = (Real.sqrt e:ℂ) := by
      rw [Real.sqrt_eq_rpow,Twilight.energySqrt,Complex.ofReal_cpow he.1]
      push_cast
      rfl
    have hp : ContinuousAt Twilight.energySqrt (e:ℂ) :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl he.1) (by norm_num)
    have hpi : |(Twilight.energySqrt (e:ℂ)).im| < 1/2 := by simp [heq]
    have hpm : rightJost g B (-(Twilight.energySqrt (e:ℂ))) x ≠ 0 := by
      rw [heq,← Complex.ofReal_neg]
      exact rightJost_ne_real hg B _ x
    have hpp : rightJost g B (Twilight.energySqrt (e:ℂ)) x ≠ 0 := by
      rw [heq]; exact rightJost_ne_real hg B _ x
    have hmh : -(1/2:ℝ) < (-(Twilight.energySqrt (e:ℂ))).im := by simp [heq]
    have h1 : ContinuousAt (fun z => |(Twilight.energySqrt z).im|) (e:ℂ) :=
      (Complex.continuous_im.continuousAt.comp hp).abs
    have h2 : ContinuousAt (fun z => rightJost g B (Twilight.energySqrt z) x) (e:ℂ) :=
      (rightJost_analytic_strip hg B x (abs_lt.mp hpi).1).continuousAt.comp hp
    have h3 : ContinuousAt (fun z => rightJost g B (-(Twilight.energySqrt z)) x) (e:ℂ) :=
      (rightJost_analytic_strip hg B x hmh).continuousAt.comp (f:=fun z => -(Twilight.energySqrt z)) hp.neg
    exact mem_interior_iff_mem_nhds.mpr ((h1.eventually_lt_const hpi).and
      ((h2.eventually_ne hpp).and (h3.eventually_ne hpm)))
  obtain ⟨d,hd,hstrip⟩ := hK.exists_cthickening_subset_open isOpen_interior hsub
  refine ⟨d,hd,?_⟩
  intro z hz hi
  change z ∈ S
  apply interior_subset (s:=S)
  apply hstrip
  apply Metric.mem_cthickening_of_dist_le z (z.re:ℂ) d K ⟨z.re,hz,rfl⟩
  have eq : z-(z.re:ℂ)=(z.im:ℂ)*I := by apply Complex.ext <;> simp
  simpa only [dist_eq_norm,eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using hi

end ABCFormal.PoschlSeries
