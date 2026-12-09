import ABCFormal.PaperOffsetCapScalar
import ABCFormal.PaperOffsetColumns
import ABCFormal.PaperOffset

/-! Ordinary outgoing residue of the matched full capped survival scalar.
The incoming germ is holomorphic at the outgoing first pole. -/
noncomputable section
namespace ABCFormal.PaperOffset.CapSolve
open Complex Filter Set Twilight Square CapWave OffsetBranch OffsetResidue
open scoped Topology

/-- No part of the incoming matrix element has a pole away from the real
energy axis on its physical momentum sheet. -/
theorem scalar_analytic_physical {s b L a h : ℝ} (hL : 0 < L) {p : ℂ}
    (hp : 0 ≤ p.im) (hz : (p^2).im ≠ 0) : AnalyticAt ℂ (scalar s b L a h) p := by
  have hn : p ≠ 0 := by rintro rfl; simp at hz
  have h1 : E s a-p^2≠0 := by
    intro eq
    apply hz
    have t := congrArg Complex.im (sub_eq_zero.mp eq)
    simpa only [E, Complex.ofReal_im] using t.symm
  have h2 : (h:ℂ)^2+p^2≠0 := by
    intro eq
    apply hz
    simpa only [← Complex.ofReal_pow, Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im]
      using congrArg Complex.im eq
  have hn3 : (h:ℂ)-I*p≠0 := by
    intro eq
    have t := congrArg (·^2) (sub_eq_zero.mp eq)
    change (h:ℂ)^2=(I*p)^2 at t
    rw [mul_pow, I_sq] at t
    exact h2 (by rw [t]; ring)
  have sq : AnalyticAt ℂ (fun z : ℂ => z^2) p := analyticAt_id.pow 2
  have u : AnalyticAt ℂ (fun z : ℂ => U s b L (z^2)) p :=
    (((wellD_analytic ..).mul (well_analytic ..)).add ((well_analytic ..).mul (wellD_analytic ..))).comp sq
  have v₀ : AnalyticAt ℂ (V s b L) (p^2) :=
    ((((analyticAt_const.sub analyticAt_id).mul (well_analytic ..)).mul (well_analytic ..))).add
      ((wellD_analytic ..).mul (wellD_analytic ..))
  have v := v₀.comp (f:=fun z : ℂ => z^2) sq
  have ip : AnalyticAt ℂ (fun z : ℂ => I*z) p := analyticAt_const.mul analyticAt_id
  have a₀ : AnalyticAt ℂ (fun z : ℂ => A (E s a) (z^2)) p := (analyticAt_const.sub sq).inv h1
  have b₀ : AnalyticAt ℂ (fun z : ℂ => B h (z^2)) p := ((analyticAt_const.add sq).inv h2).neg
  have cf := (capFinite_analytic s b a h hL.le (p^2)).comp (f:=fun z : ℂ => z^2) sq
  have c₀ : AnalyticAt ℂ (C s b L a h) p :=
    (((analyticAt_const.add ip).mul (a₀.sub b₀)).mul analyticAt_const).div (v.sub (ip.mul u))
      (PaperOffsetColumns.physical_wall_nonzero s b L hL hn hp)
  have d₀ : AnalyticAt ℂ (D s b L a h) p := (c₀.mul u).add ((a₀.sub b₀).mul analyticAt_const)
  have divc {f : ℂ → ℂ} (hf : AnalyticAt ℂ f p) (d : ℂ) :
      AnalyticAt ℂ (fun z => f z/d) p := by
    simpa only [div_eq_mul_inv,Pi.mul_def] using! hf.mul (analyticAt_const (v:=d⁻¹))
  exact divc ((((a₀.mul analyticAt_const).add (divc (b₀.mul analyticAt_const) _)).add
      (c₀.mul cf)).add ((d₀.mul analyticAt_const).div (analyticAt_const.sub ip) hn3)) _

theorem punctured_delta {s b L : ℝ} (hs : 0 ≤ s) (hb : 0 < b) (hL : 0 < L) (k : ℂ) :
    ∀ᶠ t in 𝓝[≠] k, delta s b L (t^2+(s:ℂ)^2) ≠ 0 := by
  let f (t : ℂ) := delta s b L (t^2+(s:ℂ)^2)
  have hf : AnalyticOnNhd ℂ f univ := fun z _ =>
    (delta_analytic s b L _).comp ((analyticAt_id.pow 2).add analyticAt_const)
  by_contra not_event
  have h := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ k)
    (show ∃ᶠ t in 𝓝[≠] k, f t=0 from not_event)
  have h0 := h (mem_univ 0)
  change delta s b L ((0:ℂ)^2+(s:ℂ)^2)=0 at h0
  exact delta_ne_real hs hb hL (sq_nonneg s) (by simpa [← Complex.ofReal_pow] using h0)

/-- Adding back the regular incoming scalar to the continued jump leaves the
same signed energy residue for the outgoing scalar. -/
theorem outgoing_scalar_residue {s b L a h : ℝ} {k r : ℂ}
    (hs : 0 ≤ s) (hb : 0 < b) (hL : 0 < L) (hh : 0 < h)
    (disp : b^2-h^2=a^2+s^2) (matchEq : a*Real.cos a = -h*Real.sin a)
    (hr : 0 < (exterior s k).re) (hz : (k^2).im < 0)
    (hres : Tendsto (fun t : ℂ => (k^2-t^2)*capJump s b L a h t) (𝓝[≠] k) (𝓝 r)) :
    Tendsto (fun t : ℂ => (k^2-t^2)*scalar s b L a h (exterior s t))
      (𝓝[≠] k) (𝓝 r) := by
  let p := exterior (s:ℂ)
  have hsq := exterior_sq (s:ℂ) k
  change p k ^ 2 = _ at hsq
  have hzi : ((p k)^2).im < 0 := by simpa only [hsq, ← ofReal_pow, add_im, ofReal_im, add_zero] using hz
  have hi : (p k).im < 0 := by
    by_contra hn
    have hp := le_of_not_gt hn
    rw [pow_two, mul_im] at hzi
    linarith [mul_nonneg hr.le hp, mul_nonneg hp hr.le]
  have slit : k^2+(s:ℂ)^2 ∈ slitPlane := by
    apply Or.inr
    simpa only [← ofReal_pow, add_im, ofReal_im, add_zero] using hz.ne
  have cp : ContinuousAt p k := (((analyticAt_id.pow 2).add analyticAt_const).cpow
    analyticAt_const slit).continuousAt
  have incoming : ContinuousAt (fun t : ℂ => scalar s b L a h (-p t)) k := (scalar_analytic_physical (s:=s) (b:=b) (a:=a) (h:=h) hL
    (p := -p k) (by simpa only [neg_im] using (neg_nonneg.mpr hi.le))
    (by simpa only [neg_sq] using hzi.ne)).continuousAt.comp (f:=fun t : ℂ => -p t) cp.neg
  have zero : Tendsto (fun t : ℂ => (k^2-t^2)*scalar s b L a h (-p t))
      (𝓝[≠] k) (𝓝 0) := by
    have cont : ContinuousAt (fun t : ℂ => (k^2-t^2)*scalar s b L a h (-p t)) k :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).mul incoming
    have lim := cont.continuousWithinAt (s:=({k}ᶜ : Set ℂ))
    simpa only [ContinuousWithinAt, sub_self,zero_mul] using lim
  have hsum := hres.add zero
  rw [add_zero] at hsum
  apply hsum.congr'
  have good : ∀ᶠ t in 𝓝 k, 0 < (p t).re ∧ ((p t)^2).im < 0 :=
    ((continuous_re.continuousAt.comp cp).tendsto.eventually (lt_mem_nhds hr)).and
    ((continuous_im.continuousAt.comp (cp.pow 2)).tendsto.eventually (gt_mem_nhds hzi))
  filter_upwards [good.filter_mono nhdsWithin_le_nhds, punctured_delta hs hb hL k] with t ht hδ
  have he : E s a-(p t)^2≠0 := by
    intro e
    have h' := congrArg Complex.im (sub_eq_zero.mp e)
    exact ht.2.ne (by simpa only [E,ofReal_im] using h'.symm)
  have h1 : (h:ℂ)-I*p t ≠ 0 := by
    intro e
    have H := congrArg Complex.im e
    simp [mul_im] at H
    linarith [ht.1]
  have h2 : (h:ℂ)+I*p t ≠ 0 := by
    intro e
    have H := congrArg Complex.im e
    simp [mul_im] at H
    linarith [ht.1]
  have hst : p t ^ 2=t^2+(s:ℂ)^2 := exterior_sq s t
  have H := scalar_jump (L:=L) hh disp matchEq he h1 h2 (by rwa [hst])
  rw [hst] at H
  change (k^2-t^2)*capJump s b L a h t + (k^2-t^2)*scalar s b L a h (-p t) =
    (k^2-t^2)*scalar s b L a h (p t)
  unfold capJump
  change scalar s b L a h (p t) - scalar s b L a h (-p t) = _ at H
  linear_combination -(k^2-t^2)*H

/-- Every physical first-mode branch in the crossing theorem has the same
outgoing scalar residue as its jump. The reference cap parameters and the
incoming regularity are established on that very branch. -/
theorem signed_residue_on_first_branch {s L : ℝ} (hs : 0 ≤ s) (hL : 0 < L)
    {k : ℝ → ℂ} (hk : Tendsto k atTop (𝓝 (Real.pi:ℂ)))
    (width : ∀ᶠ b in atTop, 0 < outgoingEnergyWidth (k b))
    (jump : ∀ᶠ b in atTop, Tendsto
      (fun t : ℂ => (k b^2-t^2)*capJump s b L (capA s b) (capK s b) t)
      (𝓝[≠] (k b)) (𝓝 (cappedResidue s L b (k b)))) :
    ∀ᶠ b in atTop, Tendsto
      (fun t : ℂ => (k b^2-t^2)*scalar s b L (capA s b) (capK s b) (exterior s t))
      (𝓝[≠] (k b)) (𝓝 (cappedResidue s L b (k b))) := by
  have hp : Tendsto (fun b => exterior (s:ℂ) (k b)) atTop (𝓝 (Real.sqrt (Real.pi^2+s^2):ℂ)) := by
    have ha : AnalyticAt ℂ (exterior (s:ℂ)) (Real.pi:ℂ) :=
      ((analyticAt_id.pow 2).add analyticAt_const).cpow analyticAt_const (first_slit s)
    simpa only [Function.comp_def, exterior_real] using ha.continuousAt.tendsto.comp hk
  have hpos := (continuous_re.continuousAt.tendsto.comp hp).eventually
    (lt_mem_nhds (show 0 < (Real.sqrt (Real.pi^2+s^2):ℂ).re by
      rw [ofReal_re]; positivity))
  filter_upwards [width, jump, hpos, cap_parameters_equations s, eventually_gt_atTop (0:ℝ)]
    with b hγ hr hext hcap hb
  apply outgoing_scalar_residue hs hb hL hcap.1 hcap.2.1 hcap.2.2 hext _ hr
  unfold outgoingEnergyWidth at hγ
  linarith

/-- Both the limiting unit pole weight and the two coefficient-ten
denominators now refer to the outgoing capped scalar matrix element itself. -/
theorem capped_physical_pole_crossing {s L : ℝ} (hs : 0 ≤ s) (hL : 0 < L) :
    ∃ k : ℝ → ℂ, Tendsto k atTop (𝓝 (Real.pi:ℂ)) ∧
      (∀ᶠ b in atTop, Tendsto
        (fun t : ℂ => (k b^2-t^2)*scalar s b L (capA s b) (capK s b) (exterior s t))
        (𝓝[≠] (k b)) (𝓝 (cappedResidue s L b (k b)))) ∧
      Tendsto (fun b => ‖cappedResidue s L b (k b)‖) atTop (𝓝 1) ∧
      Tendsto (fun b => capCount s L b (k b)/(b*L)) atTop (𝓝 10) ∧
      Tendsto (fun b => capCount s L b (k b)/(Real.sqrt (b^2-(k b^2).re-s^2)*L))
        atTop (𝓝 10) := by
  obtain ⟨k,hk,_,_,_,jump,_,amp,late,_,T,_,R⟩ := common_scalar_crossings hs hL
  exact ⟨k,hk,signed_residue_on_first_branch hs hL hk (late.mono fun _ hi => hi.1) jump,
    amp,T,R⟩

end ABCFormal.PaperOffset.CapSolve
