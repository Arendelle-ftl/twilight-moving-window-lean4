import ABCFormal.PoschlFourier
import ABCFormal.ParameterIntegral

/-! Compact real nonnegative preparations for the Pöschl–Teller barrier.
The threshold projection is the spatial integral of the matched Dirichlet
solution against the input. It is strictly positive at the numerator level. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Complex MeasureTheory
open scoped Topology Interval NNReal

private theorem profile_joint {g : ℝ} (hg : 0 ≤ g) {p w : ℂ}
    (hp : ‖p‖ < 1/2) (hw : ‖w‖ < 1) :
    ContinuousAt (fun u : ℂ × ℂ => profile g u.1 u.2) (p,w) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hw
  let S := {u : ℂ × ℂ | ‖u.1‖ ≤ 1/2 ∧ ‖u.2‖ ≤ r}
  have hS : S ∈ 𝓝 (p,w) :=
    ((continuous_fst.norm.continuousAt (x:=(p,w))).eventually_le_const hp).and
      ((continuous_snd.norm.continuousAt (x:=(p,w))).eventually_le_const hr)
  obtain ⟨M,hM⟩ := major_bounded hg
  have hM0 : 0 ≤ M := le_trans (by norm_num [major] : 0 ≤ major g 0) (hM 0)
  have hc : ContinuousOn (fun u : ℂ × ℂ => profile g u.1 u.2) S := by
    apply continuousOn_tsum (f := fun n (u : ℂ × ℂ) => coeff g u.1 n * u.2^n)
      (s := S) (u:=fun n : ℕ => M*r^n)
    · intro n
      exact ((coeff_continuous g n).comp continuous_fst.continuousOn (fun _ (h : _ ∈ S) => h.1)).mul
        (continuous_snd.pow n).continuousOn
    · exact (summable_geometric_of_lt_one ((norm_nonneg _).trans hr.le) hr').mul_left M
    · intro n u hu
      rw [norm_mul,norm_pow]
      exact mul_le_mul ((coeff_bound hg hu.1 n).trans (hM n)) (pow_le_pow_left₀
        (norm_nonneg _) hu.2 n) (by positivity) hM0
  exact hc.continuousAt hS

abbrev MomDisk := {p : ℂ // ‖p‖ < 1/2}

theorem jost_joint {g : ℝ} (hg : 0 ≤ g) (B : ℝ) :
    Continuous (fun z : MomDisk × ℝ => rightJost g B z.1.1 z.2) := by
  have hp : Continuous (fun z : MomDisk × ℝ => z.1.1) := continuous_subtype_val.comp continuous_fst
  have hw : Continuous (wallArgument B) := by
    change Continuous (fun x : ℝ => 1 / (1 + Real.exp (2*(x-B))))
    fun_prop (disch := intro x; positivity)
  apply Continuous.mul
  · exact Complex.continuous_exp.comp ((continuous_const.mul hp).mul (Complex.continuous_ofReal.comp continuous_snd))
  · apply continuous_iff_continuousAt.mpr
    intro z
    have hz : ‖(wallArgument B z.2:ℂ)‖ < 1 := by
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wallArgument_mem B z.2).1] using
        (wallArgument_mem B z.2).2
    exact (profile_joint hg z.1.2 hz).comp (f := fun v : MomDisk × ℝ => ((v.1:ℂ),(wallArgument B v.2:ℂ))) (x:=z)
      ((hp.prodMk (Complex.continuous_ofReal.comp (hw.comp continuous_snd))).continuousAt (x:=z))

theorem numerator_joint {g : ℝ} (hg : 0 ≤ g) (B : ℝ) :
    Continuous (fun z : MomDisk × ℝ => dirichletNumerator g B z.1.1 z.2) := by
  have hj := jost_joint hg B
  exact ((hj.comp (continuous_fst.prodMk continuous_const)).mul
    (hj.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)))).sub
    ((hj.comp (continuous_fst.prodMk continuous_const)).mul hj)

end ABCFormal.PoschlSeries
