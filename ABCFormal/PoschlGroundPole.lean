import ABCFormal.PoschlPhysicalLimit
import ABCFormal.PathwiseUniform
import ABCFormal.PoschlLowMode
import ABCFormal.PoschlMassResult

/-! Select true simple outgoing half-line poles from the translated wall
determinant and infer their tunnelling width without a pole-data assumption. -/
noncomputable section
open Filter Set Metric Complex
open scoped Topology
namespace ABCFormal.PoschlSeries

theorem physical_wall_local_limit {c : ℝ} (hc : 0<c) :
    TendstoLocallyUniformlyOn (finiteWall c) (secularLimit c) atTop (ball 0 (1/2:ℝ)) := by
  apply ABCFormal.pathwise_locallyUniform' isOpen_ball
  exact fun p hp P hP => physical_wall_path_limit hc (by simpa [Metric.mem_ball] using hp) hP

private theorem sec_deriv_nonzero {c : ℝ} {p : ℂ} (hp : ‖p‖<1/2) (h0 : limitingWall c p=0)
    (h1 : deriv (limitingWall c) p≠0) : deriv (secularLimit c) p≠0 := by
  let G := fun z : ℂ => Gamma (1-I*z)
  have hg : 0<(1-I*p).re := by simp [Complex.mul_re]; linarith [(abs_lt.mp (p.abs_im_le_norm.trans_lt hp)).1]
  have ha : DifferentiableAt ℂ G p := (Complex.differentiableAt_Gamma _ (fun n hn => by
    rw [hn] at hg; simp at hg; exact (not_lt_of_ge (Nat.cast_nonneg n)) hg)).comp p
    ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
  change deriv (fun z => 2*(G z)^2*limitingWall c z) p≠0
  have hf : DifferentiableAt ℂ (fun z => (2 : ℂ) * G z ^ 2) p :=
    (differentiableAt_const _).fun_mul (ha.fun_pow 2)
  rw [(hf.hasDerivAt.fun_mul (differentiableAt_of_deriv_ne_zero h1).hasDerivAt).deriv,h0,
    mul_zero,zero_add]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (Gamma_ne_zero_of_re_pos hg))) h1

private theorem deriv_right_factor_ne_zero (f g : ℂ → ℂ) (p : ℂ)
    (hf : DifferentiableAt ℂ f p) (hg : DifferentiableAt ℂ g p) (hzero : g p = 0)
    (hprod : deriv (fun z => f z * g z) p ≠ 0) : deriv g p ≠ 0 := by
  intro hd
  apply hprod
  rw [(hf.hasDerivAt.fun_mul hg.hasDerivAt).deriv, hzero, hd]
  simp

set_option maxHeartbeats 1000000 in
private theorem jost_deriv_of_finite {c q : ℝ} (hq : 0<q) {p : ℂ} (hp : ‖p‖<1/2)
    (hw : rightJost (q^2) (Real.log (c*q)) p 0=0) (hD : deriv (finiteWall c q) p≠0) :
    deriv (fun z => rightJost (q^2) (Real.log (c*q)) z 0) p ≠ 0 := by
  let C : ℂ := (q:ℂ) * (realProfile (q^2) (1/2):ℂ)^2
  let U := fun z : ℂ => 2 * I * z
  let A := fun z : ℂ => U z / (C * Complex.exp (U z * (Real.log q:ℂ)))
  let J := fun z : ℂ => rightJost (q^2) (Real.log (c*q)) z 0
  have hC : C ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne') (pow_ne_zero _ (crest_norm_ne q))
  have hU : DifferentiableAt ℂ U p := differentiableAt_id.const_mul (2 * I)
  have hExp : DifferentiableAt ℂ (fun z => Complex.exp (U z * (Real.log q:ℂ))) p :=
    Complex.differentiable_exp.differentiableAt.comp p (hU.mul_const _)
  have hA : DifferentiableAt ℂ A p := hU.fun_div (hExp.const_mul C) (mul_ne_zero hC (Complex.exp_ne_zero _))
  have hJ : DifferentiableAt ℂ J p := (rightJost_analytic_at (sq_nonneg q) (Real.log (c*q)) 0 hp).differentiableAt
  have eq : finiteWall c q = fun z => A z * J z := by
    funext z
    exact mul_div_right_comm _ _ _
  apply deriv_right_factor_ne_zero A J p hA hJ hw
  exact eq ▸ hD

theorem poles_of_simple_limit {c p₀ : ℝ} (hc : 0<c) (hp₀ : 0<p₀) (hp₁ : p₀<1/2)
    (h0 : limitingWall c p₀=0) (h1 : deriv (limitingWall c) (p₀:ℂ)≠0) :
    ∃ r : ℝ, 0<r ∧ ∃ P : ℝ → ℂ, Tendsto P atTop (𝓝 (p₀:ℂ)) ∧
      (∀ᶠ q : ℝ in atTop, P q∈closedBall (p₀:ℂ) r ∧ (P q).re>0 ∧ (P q).im<0 ∧
        rightJost (q^2) (Real.log (c*q)) (P q) 0=0 ∧
        deriv (fun z => rightJost (q^2) (Real.log (c*q)) z 0) (P q)≠0 ∧
        ∀ w∈closedBall (p₀:ℂ) r, rightJost (q^2) (Real.log (c*q)) w 0=0 → w=P q) ∧
      Tendsto (fun q : ℝ => Real.log (1/(-2*((P q)^2).im))/(Real.pi*q)) atTop (𝓝 2) := by
  let U := ball (0:ℂ) (1/2:ℝ)
  have hp : ‖(p₀:ℂ)‖<1/2 := by simpa [Real.norm_eq_abs,abs_of_pos hp₀] using hp₁
  have ha : (p₀:ℂ)∈U := by simpa [U,Metric.mem_ball] using hp
  have hf : ∀ᶠ q in atTop, DifferentiableOn ℂ (finiteWall c q) U := Eventually.of_forall
    (fun q z hz => (finiteWall_analytic c q (by simpa [U,Metric.mem_ball] using hz)).differentiableAt.differentiableWithinAt)
  have hz₀ : secularLimit c p₀=0 := by change 2*(Gamma _)^2*limitingWall c p₀=0; rw [h0,mul_zero]
  obtain ⟨r,hr,hsub,P,hP,hs⟩ := select_simple_of_locally_uniform isOpen_ball ha
    (physical_wall_local_limit hc) hf hz₀ (sec_deriv_nonzero hp h0 h1)
  have hre : Tendsto (fun q => (P q).re) atTop (𝓝 p₀) := (continuous_re.tendsto _).comp hP
  have hphys : ∀ᶠ q : ℝ in atTop, P q∈closedBall (p₀:ℂ) r ∧ (P q).re>0 ∧ (P q).im<0 ∧
        rightJost (q^2) (Real.log (c*q)) (P q) 0=0 ∧
        deriv (fun z => rightJost (q^2) (Real.log (c*q)) z 0) (P q)≠0 ∧
        ∀ w∈closedBall (p₀:ℂ) r, rightJost (q^2) (Real.log (c*q)) w 0=0 → w=P q := by
    filter_upwards [hs,hre.eventually (lt_mem_nhds hp₀),eventually_gt_atTop (0:ℝ)] with q hh hr' hq
    have hn : P q≠0 := by intro h; simp [h] at hr'
    have hz := (finiteWall_zero hq hn).mp hh.2.1
    have hpn : ‖P q‖<1/2 := by simpa [U,Metric.mem_ball] using hsub hh.1
    refine ⟨hh.1,hr',physical_pole_im_neg (sq_nonneg q) hpn.le hr' _ hz,hz,
      jost_deriv_of_finite hq hpn hz hh.2.2.1,?_⟩
    intro w hw hw₀
    apply hh.2.2.2 w hw
    unfold finiteWall; rw [hw₀,mul_zero,zero_div]
  exact ⟨r,hr,P,hP,hphys,cavity_pole_width_action hc hp₀ hp₁ hP (hphys.mono (fun q h => h.2.2.2.1))⟩

/-- Near zero the normalized determinant has an artificial root at every
height. Simplicity of its limiting zero implies a uniform neighborhood with
no physical poles, since the actual threshold wall value is positive. -/
theorem jost_gap_zero {c : ℝ} (hc : 0<c) (h1 : deriv (limitingWall c) 0≠0) :
    ∃ r : ℝ, 0<r ∧ ∀ᶠ q : ℝ in atTop, ∀ z∈ball (0:ℂ) r,
      rightJost (q^2) (Real.log (c*q)) z 0≠0 := by
  have h0 : limitingWall c 0=0 := by simp [limitingWall]
  have h' : secularLimit c 0=0 := by change 2*(Gamma _)^2*limitingWall c 0=0; rw [h0,mul_zero]
  have ha : (0:ℂ) ∈ ball (0:ℂ) (1/2:ℝ) := mem_ball_self (by norm_num)
  have hf : ∀ᶠ q in atTop, DifferentiableOn ℂ (finiteWall c q) (ball (0:ℂ) (1/2:ℝ)) :=
    Eventually.of_forall (fun q z hz => (finiteWall_analytic c q (by simpa [Metric.mem_ball] using hz)).differentiableAt.differentiableWithinAt)
  obtain ⟨r,hr,-,P,-,hs⟩ := select_simple_of_locally_uniform isOpen_ball ha
    (physical_wall_local_limit hc) hf h' (sec_deriv_nonzero (by norm_num) h0 h1)
  refine ⟨r,hr,?_⟩
  filter_upwards [hs] with q h z hz hzero
  have hp := h.2.2.2 (0:ℂ) (mem_closedBall_self hr.le) (by simp [finiteWall])
  have hz₀ := h.2.2.2 z (ball_subset_closedBall hz) (by simp [finiteWall,hzero])
  rw [hz₀,←hp] at hzero
  exact rightJost_zero_ne (sq_nonneg q) _ _ hzero

/-- Every nonzero limiting determinant value excludes physical poles in a
uniform open neighborhood for every sufficiently high barrier. -/
theorem jost_gap_of_limiting_ne {c : ℝ} (hc : 0<c) {p : ℂ} (hp : ‖p‖<1/2)
    (h0 : limitingWall c p ≠ 0) : ∃ r : ℝ, 0<r ∧ ∀ᶠ q : ℝ in atTop, ∀ z∈ball p r,
      rightJost (q^2) (Real.log (c*q)) z 0≠0 := by
  have hg : 0<(1-I*p).re := by simp [Complex.mul_re]; linarith [(abs_lt.mp (p.abs_im_le_norm.trans_lt hp)).1]
  have h' : secularLimit c p≠0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Gamma_ne_zero_of_re_pos hg))) h0
  have H := ABCFormal.pathwise_joint_limit (F:=finiteWall c) (p:=p) (fun P hP => physical_wall_path_limit hc hp hP)
  obtain ⟨s,hs,V,hV,hh⟩ := eventually_prod_iff.mp (H.eventually_ne h')
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r,hr,?_⟩
  filter_upwards [hs] with q hq z hz hzero
  exact hh hq (hball hz) (by simp [finiteWall,hzero])

/-- All real momenta below the first resonance are excluded as accumulation
points of outgoing poles. This includes the continuum endpoint. -/
theorem physical_lowest_near_real_width :
    ∃ P₀ : ℝ → ℝ, Tendsto (fun c => P₀ c*Real.log c) atTop (𝓝 Real.pi) ∧
      ∀ᶠ c : ℝ in atTop, 0<P₀ c ∧ P₀ c<1/2 ∧
        (∀ t : ℝ, 0≤t → t<P₀ c → ∃ δ : ℝ, 0<δ ∧ ∀ᶠ q : ℝ in atTop,
          ∀ z∈ball (t:ℂ) δ, rightJost (q^2) (Real.log (c*q)) z 0≠0) ∧
        ∃ r : ℝ, 0<r ∧ ∃ P : ℝ→ℂ, Tendsto P atTop (𝓝 (P₀ c:ℂ)) ∧
        (∀ᶠ q : ℝ in atTop, P q∈closedBall (P₀ c:ℂ) r ∧ (P q).re>0 ∧ (P q).im<0 ∧
          rightJost (q^2) (Real.log (c*q)) (P q) 0=0 ∧
          deriv (fun z => rightJost (q^2) (Real.log (c*q)) z 0) (P q)≠0 ∧
          ∀ w∈closedBall (P₀ c:ℂ) r, rightJost (q^2) (Real.log (c*q)) w 0=0 → w=P q) ∧
        Tendsto (fun q : ℝ => Real.log (1/(-2*((P q)^2).im))/(Real.pi*q)) atTop (𝓝 2) := by
  obtain ⟨P₀,hP,h⟩ := exists_first_limiting_mode
  refine ⟨P₀,hP,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with c hh hc
  obtain ⟨hp,hp',hr,h0,h1,hz,hlow⟩ := hh
  refine ⟨hp,hp',?_,poles_of_simple_limit hc hp hp' h0 h1⟩
  intro t ht htp
  rcases ht.eq_or_lt with h|ht
  · subst t; simpa using jost_gap_zero hc hz
  · have htn : ‖(t:ℂ)‖<1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using htp.trans hp'
    exact jost_gap_of_limiting_ne hc htn (fun ht₀ => htp.ne <| hlow t ht (htp.trans hr).le ht₀)

end ABCFormal.PoschlSeries
