import ABCFormal.MovingHighFlux
import ABCFormal.FourierEndpoint
import Mathlib.Analysis.Complex.Liouville

/-! Analytic continuation of the real-axis flux bound to an energy strip of
height twice the first resonance width. -/
noncomputable section
namespace ABCFormal.MovingHigh
open Set Complex Filter Metric ProfileModel ProfileTransfer ProfileBasis ProfileEndpoint
open scoped Topology

private theorem column_jost_entire {V : ℝ → ℝ} (f g : Column V) (a d : ℝ) :
    Differentiable ℂ (ProfileEndpoint.jost f g a d) := by
  intro p
  have hs : DifferentiableAt ℂ (fun z : ℂ => z^2) p := by fun_prop
  have hd : DifferentiableAt ℂ (exitD f g a d) (p^2) :=
    (((f.av d (p^2)).mul (Square.well_analytic 0 a (p^2))).add
      ((g.av d (p^2)).mul (Square.wellD_analytic 0 a (p^2)))).differentiableAt
  have hy : DifferentiableAt ℂ (exitY f g a d) (p^2) :=
    (((f.ay d (p^2)).mul (Square.well_analytic 0 a (p^2))).add
      ((g.ay d (p^2)).mul (Square.wellD_analytic 0 a (p^2)))).differentiableAt
  simpa only [ProfileEndpoint.jost, Function.comp_def, Pi.sub_def, Pi.mul_def, id_eq] using!
    (hd.comp p hs).sub ((differentiableAt_id.const_mul I).mul (hy.comp p hs))

private theorem jost_entire (B : Barrier) (q : ℝ) : Differentiable ℂ (B.jost q) :=
  column_jost_entire (neumann B.finite q) (dirichlet B.finite q) B.a B.d

private theorem local_move {F : ℂ→ℂ} (hF : Differentiable ℂ F) {K C r : ℝ}
    (hK : 0≤K) (hC : 0<C) (hr : 4≤r)
    (hu : ∀ p : ℂ, |p.im|≤2 → p≠0 → ‖F p‖≤C*(1+K/‖p‖))
    {p : ℂ} (ht : r≤|p.re|) (hi : |p.im|≤1) :
    ‖F p-F (p.re:ℂ)‖ ≤ 2*C*(1+K/r)*|p.im| := by
  let t : ℂ := p.re
  have hr0 : 0<r := by linarith
  have hT : ‖t‖=|p.re| := by simp [t]
  have hdist : ‖p-t‖=|p.im| := by
    rw [show p-t=p.im*I by apply Complex.ext <;> simp [t]]
    simp
  have hd (u : ℂ) (hu' : u∈closedBall t 1) : ‖deriv F u‖≤2*C*(1+K/r) := by
    have H := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f:=F) (c:=u) (R:=1)
      (C:=2*C*(1+K/r)) zero_lt_one hF.diffContOnCl
    rw [div_one] at H
    apply H
    intro v hv
    have hdist' : dist v t ≤ 2 := by
      calc dist v t ≤ dist v u + dist u t := dist_triangle .. 
        _ ≤ 2 := by rw [mem_sphere.mp hv];linarith [mem_closedBall.mp hu']
    rw [dist_eq_norm] at hdist'
    have hiv : |v.im|≤2 := by simpa [t] using (Complex.abs_im_le_norm (v-t)).trans hdist'
    have hn := norm_sub_norm_le t v
    rw [norm_sub_rev,hT] at hn
    have hR : r/2 ≤ ‖v‖ := by linarith
    have hnv : 0<‖v‖ := by linarith
    have hfrac : K/‖v‖≤2*(K/r) := by
      rw [div_le_iff₀ hnv]
      apply le_trans _ (mul_le_mul_of_nonneg_left hR (by positivity : 0≤2*(K/r)))
      field_simp; exact le_rfl
    refine (hu v hiv (norm_pos_iff.mp hnv)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hfrac hC.le,hC.le]
  have H := (convex_closedBall t (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hF u).hasDerivAt.hasDerivWithinAt) hd (mem_closedBall_self zero_le_one)
    (show p∈closedBall t 1 by simpa [mem_closedBall,dist_eq_norm,hdist] using hi)
  rwa [hdist] at H

/-- Full high-energy component of the pole-free strip.  Both continuations
are controlled by the same constant, including the entire shifted line. -/
theorem jost_strip (B : Barrier) (P : ℝ→ℂ) (w : ℝ) (hw : 0<w)
    (hwlim : Tendsto (fun q => B.K q^2*Barrier.Gamma P q) atTop (𝓝 w)) :
    ∃ M C : ℝ, 1≤M ∧ 0<C ∧ ∀ᶠ q in atTop, ∀ z : ℂ, M≤z.re →
      |z.im|≤2*Barrier.Gamma P q →
      1/(C*(1+B.K q/Real.sqrt z.re))≤‖B.jost q (rootEnergy z)‖ ∧
      1/(C*(1+B.K q/Real.sqrt z.re))≤‖B.jost q (-rootEnergy z)‖ := by
  obtain ⟨C,hC,hu,hl⟩ := jost_bounds B
  let m := 4 + 32*C^2*(w+1) + 2*(w+1)
  have hm : 4≤m := by dsimp [m]; nlinarith [mul_nonneg (sq_nonneg C) (by linarith : 0≤w+1)]
  have hm0 : 0<m := by linarith
  have hm' : 32*C^2*(w+1)≤m^2 := by
    have h : 32*C^2*(w+1)≤m := by dsimp [m];linarith
    exact h.trans (by nlinarith [sq_nonneg (m-1)])
  refine ⟨m^2,2*C,by nlinarith [sq_nonneg (m-1)],by positivity,?_⟩
  filter_upwards [B.K_top.eventually_ge_atTop m,hwlim.eventually_le_const (lt_add_one w),
    hwlim.eventually_const_le hw] with q hK hwidth hpos
  change B.K q^2*Barrier.Gamma P q≤w+1 at hwidth
  change 0≤B.K q^2*Barrier.Gamma P q at hpos
  have hK0 := hm0.trans_le hK
  have hg := nonneg_of_mul_nonneg_right hpos (sq_pos_of_pos hK0)
  have hsmall : 2*Barrier.Gamma P q≤1 := by
    have hm2 : 2*(w+1)≤(B.K q)^2 := by
      have H : 2*(w+1)≤m := by dsimp [m];nlinarith [mul_nonneg (sq_nonneg C) (by linarith : 0≤w+1)]
      nlinarith only [H,hK,hm,sq_nonneg (B.K q-1)]
    have H := mul_le_mul_of_nonneg_right hm2 hg
    apply le_of_mul_le_mul_left (a:=w+1) _ (by linarith)
    nlinarith only [H,hwidth]
  intro z hz hi
  let r := Real.sqrt z.re
  have hreal : 0≤z.re := (sq_nonneg _).trans hz
  have hr : m≤r := (Real.le_sqrt hm0.le hreal).mpr hz
  have hr0 := hm0.trans_le hr
  let T := 1+B.K q/r
  have hT : 0<T := by dsimp [T]; positivity
  have hTK : T ≤ 2*(B.K q/m) := by
    have H := div_le_div_of_nonneg_left hK0.le hm0 hr
    have H1 : 1≤B.K q/m := (one_le_div hm0).mpr hK
    dsimp [T];linarith
  have hbudget : 8*C^2*T^2*Barrier.Gamma P q ≤ 1 := by
    have hTs := pow_le_pow_left₀ hT.le hTK 2
    have H := mul_le_mul_of_nonneg_right hTs hg
    have hmg := mul_le_mul_of_nonneg_left hwidth (by positivity : 0≤32*C^2)
    apply le_of_mul_le_mul_right (a:=m^2) _ (sq_pos_of_pos hm0)
    have hrel : (2*(B.K q/m))^2*Barrier.Gamma P q*m^2=4*(B.K q^2*Barrier.Gamma P q) := by field_simp; ring
    have hTs2 := mul_le_mul_of_nonneg_right H (sq_nonneg m)
    rw [hrel] at hTs2
    nlinarith only [mul_le_mul_of_nonneg_left hTs2 (by positivity : 0≤8*C^2),hmg,hm']
  have bound (p : ℂ) (he : p^2=z) : 1/((2*C)*T) ≤ ‖B.jost q p‖ := by
    have hRe : p.re^2-p.im^2=z.re := by simpa [pow_two,Complex.mul_re] using congrArg re he
    have hIm : 2*p.re*p.im=z.im := by
      have H := congrArg im he; simp only [pow_two,Complex.mul_im] at H; nlinarith only [H]
    have ht : r ≤ |p.re| := (Real.sqrt_le_iff).mpr ⟨abs_nonneg _,by rw [sq_abs];nlinarith [sq_nonneg p.im]⟩
    have ht0 : 0 < |p.re| := hr0.trans_le ht
    have ha := congrArg abs hIm
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
    have hip : |p.im|≤2*Barrier.Gamma P q := by
      have h := mul_le_mul_of_nonneg_right (show 1≤2*|p.re| by linarith) (abs_nonneg p.im)
      linarith
    have hd := local_move (jost_entire B q) hK0.le hC (hm.trans hr) (hu q) ht (hip.trans hsmall)
    have hl' := hl q p.re (abs_pos.mp ht0)
    have hTf : 1+B.K q/|p.re| ≤ T :=
      add_le_add_right (div_le_div_of_nonneg_left hK0.le hr0 ht) _
    have H1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTf hC.le)
      (norm_nonneg (B.jost q (p.re:ℂ)))
    have hfd := norm_sub_norm_le (B.jost q (p.re:ℂ)) (B.jost q p)
    rw [norm_sub_rev] at hfd
    have hD := hd.trans (mul_le_mul_of_nonneg_left hip (by change 0≤2*C*T; positivity))
    have H2 : C*T*(‖B.jost q (p.re:ℂ)‖-‖B.jost q p‖)≤C*T*(2*C*T*(2*Barrier.Gamma P q)) :=
      mul_le_mul_of_nonneg_left (hfd.trans hD) (mul_pos hC hT).le
    rw [div_le_iff₀ (by positivity : 0<(2*C)*T)]
    have hhalf : C*T*(2*C*T*(2*Barrier.Gamma P q)) ≤ 1/2 := by
      linear_combination (norm := (ring_nf; norm_num)) hbudget / 2
    linear_combination (norm := (ring_nf; norm_num)) 2*(hl'.trans H1) + 2*(H2.trans hhalf)
  have hs : rootEnergy z^2=z := Twilight.energySqrt_sq z
  exact ⟨bound _ hs,bound _ ((neg_sq _).trans hs)⟩

end ABCFormal.MovingHigh
