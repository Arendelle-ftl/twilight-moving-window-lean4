import ABCFormal.PaperPoschlGroundDomain
import ABCFormal.PaperPhysicalResolvent
import ABCFormal.OperatorSpectrum

/-!
# The capped ground energy is the bottom of the spectrum

The variational statements for the capped operators are formulated on the real
Dirichlet form domain, the closure of interior `C¹` tests in the graph norm. This
module transfers the Rayleigh bound to the domain of the self-adjoint complex
operator: core functions vanishing at the wall belong to the form domain, the form
of a core function is the sum of the forms of its real and imaginary parts, and
graph closure extends the bound to the whole domain. With the eigenvector this
gives `e_q = min σ(H_q^cap)` for Proposition 4.10 and Lemma 8.5.
-/

noncomputable section
namespace ABCFormal.PaperCriteriaForm
open Filter Real Set MeasureTheory Function Twilight
open scoped Topology ENNReal ContDiff ComplexConjugate

private def wallCutoff (y : ℝ) : ℝ := smoothTransition (y - 1)

private theorem wallCutoff_smooth : ContDiff ℝ ∞ wallCutoff :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem wallCutoff_zero {y : ℝ} (hy : y ≤ 1) : wallCutoff y = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

private theorem wallCutoff_one {y : ℝ} (hy : 2 ≤ y) : wallCutoff y = 1 :=
  smoothTransition.one_of_one_le (by linarith)

private theorem wallCutoff_mem (y : ℝ) : 0 ≤ wallCutoff y ∧ wallCutoff y ≤ 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

private theorem wallCutoff_deriv_zero {y : ℝ} (hy : 2 < y) : deriv wallCutoff y = 0 := by
  have h : wallCutoff =ᶠ[𝓝 y] fun _ => 1 :=
    (lt_mem_nhds hy).mono fun t ht => wallCutoff_one ht.le
  rw [h.deriv_eq, deriv_const]

private theorem wallCutoff_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖deriv wallCutoff y‖ ≤ C := by
  have hc : Continuous (deriv wallCutoff) := wallCutoff_smooth.continuous_deriv (by simp)
  have hs : HasCompactSupport (deriv wallCutoff) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (1:ℝ)) (b := 2))
    intro y hy
    rcases lt_or_ge y 1 with h | h
    · have e : wallCutoff =ᶠ[𝓝 y] fun _ => 0 :=
        (gt_mem_nhds h).mono fun t ht => wallCutoff_zero ht.le
      rw [e.deriv_eq, deriv_const]
    · exact wallCutoff_deriv_zero (lt_of_not_ge fun h' => hy ⟨h, h'⟩)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

private theorem tendsto_toLp_dominated {F : ℕ → ℝ → ℝ} {f B : ℝ → ℝ}
    (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ) (hB : MemLp B 2 μ)
    (hb : ∀ n x, 0 < x → ‖F n x - f x‖ ≤ B x)
    (hlim : ∀ x, 0 < x → ∀ᶠ n in atTop, F n x = f x) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  let d := fun n x => (F n x - f x) ^ 2
  have he (n : ℕ) : ‖(hF n).toLp (F n) - hf.toLp f‖ ^ 2 = ∫ x, d n x ∂μ := by
    rw [mass_eq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hF n).toLp (F n)) (hf.toLp f), (hF n).coeFn_toLp,
      hf.coeFn_toLp] with x hd h1 h2
    rw [hd, Pi.sub_apply, h1, h2]
  have hI : Tendsto (fun n => ∫ x, d n x ∂μ) atTop (𝓝 0) := by
    have hL := tendsto_integral_of_dominated_convergence (μ := μ) (F := d) (f := fun _ => (0:ℝ))
      (fun x => (B x) ^ 2) (fun n => ((hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable).pow 2)
      hB.integrable_sq
      (fun n => (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun x (hx : 0 < x) => by
        have h := hb n x hx
        rw [Real.norm_eq_abs] at h
        change ‖(F n x - f x) ^ 2‖ ≤ B x ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2)
      ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun x hx =>
        (tendsto_const_nhds (x := (0:ℝ))).congr' ((hlim x hx).mono fun n h => by simp [d, h]))
    simpa using hL
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hN : Tendsto (fun n => ‖(hF n).toLp (F n) - hf.toLp f‖ ^ 2) atTop (𝓝 0) :=
    hI.congr fun n => (he n).symm
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (continuous_sqrt.tendsto _).comp hN

/-- A real `C¹` function with compact support that vanishes at the wall belongs, with
its derivative, to the Dirichlet form domain. The approximants `χ(nx) f(x)` vanish near
the wall; the derivative of the cutoff contributes at most `2 C sup|f'|` on `[1/n, 2/n]`,
because `|f(x)| ≤ x sup|f'|` there. -/
theorem vanishing_mem_dirichletFormDomain {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (h0 : f 0 = 0) (hu : MemLp f 2 μ) (hv : MemLp (deriv f) 2 μ) :
    (hu.toLp f, hv.toLp (deriv f)) ∈ dirichletFormDomain := by
  obtain ⟨C, hC0, hC⟩ := wallCutoff_deriv_bound
  obtain ⟨M, hM⟩ := hc.deriv.exists_bound_of_continuous (hf.continuous_deriv le_rfl)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let N : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hN (n : ℕ) : 1 ≤ N n := by simp [N]
  have ht (x : ℝ) (hx : 0 < x) : Tendsto (fun n => N n * x) atTop atTop :=
    Tendsto.atTop_mul_const hx (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F : ℕ → ℝ → ℝ := fun n x => wallCutoff (N n * x) * f x
  have hFd (n : ℕ) (x : ℝ) : HasDerivAt (F n)
      (deriv wallCutoff (N n * x) * N n * f x + wallCutoff (N n * x) * deriv f x) x := by
    have h1 : HasDerivAt (fun x => wallCutoff (N n * x)) (deriv wallCutoff (N n * x) * N n) x := by
      have h := ((wallCutoff_smooth.differentiable (by simp) (N n * x)).hasDerivAt).comp x
        ((hasDerivAt_id x).const_mul (N n))
      simpa only [Function.comp_def, mul_one] using h
    exact h1.mul ((hf.differentiable one_ne_zero x).hasDerivAt)
  have hF1 (n : ℕ) : ContDiff ℝ 1 (F n) :=
    ((wallCutoff_smooth.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).mul hf
  have hFc (n : ℕ) : HasCompactSupport (F n) := hc.mul_left
  have hFs (n : ℕ) : tsupport (F n) ⊆ Ioi 0 := by
    have hpos : 0 < 1 / N n := by have := hN n; positivity
    have hsub : support (F n) ⊆ Ici (1 / N n) := by
      intro x hx
      by_contra h
      apply hx
      have hx' : x < 1 / N n := lt_of_not_ge h
      have hle : N n * x ≤ 1 := by
        rw [lt_div_iff₀ (by linarith [hN n])] at hx'
        linarith
      simp only [F, wallCutoff_zero hle, zero_mul]
    exact fun x hx => lt_of_lt_of_le hpos (closure_minimal hsub isClosed_Ici hx)
  have hmF (n : ℕ) : MemLp (F n) 2 μ := (hF1 n).continuous.memLp_of_hasCompactSupport (hFc n)
  have hmD (n : ℕ) : MemLp (deriv (F n)) 2 μ :=
    ((hF1 n).continuous_deriv le_rfl).memLp_of_hasCompactSupport (hFc n).deriv
  have hfx (x : ℝ) (hx : 0 ≤ x) : ‖f x‖ ≤ M * x := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun t _ => (hf.differentiable one_ne_zero t).hasDerivAt)
      ((hf.continuous_deriv le_rfl).intervalIntegrable 0 x)
    rw [h0, sub_zero] at e
    rw [← e]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := M)
      (f := deriv f) (fun t _ => hM t)
    rwa [sub_zero, abs_of_nonneg hx] at h
  have tF : Tendsto (fun n => (hmF n).toLp (F n)) atTop (𝓝 (hu.toLp f)) := by
    apply tendsto_toLp_dominated hmF hu hu.norm
    · intro n x _
      obtain ⟨h1, h2⟩ := wallCutoff_mem (N n * x)
      have e : F n x - f x = (wallCutoff (N n * x) - 1) * f x := by simp only [F]; ring
      rw [e, norm_mul, Real.norm_eq_abs (wallCutoff _ - 1), abs_of_nonpos (by linarith)]
      nlinarith [norm_nonneg (f x)]
    · intro x hx
      filter_upwards [(ht x hx).eventually_ge_atTop 2] with n hn
      simp only [F, wallCutoff_one hn, one_mul]
  have tD : Tendsto (fun n => (hmD n).toLp (deriv (F n))) atTop (𝓝 (hv.toLp (deriv f))) := by
    let B : ℝ → ℝ := fun x => 2 * ‖deriv f x‖ + (Iic (2:ℝ)).indicator (fun _ => 2 * C * M) x
    have hfin : μ (Iic (2:ℝ)) ≠ (⊤ : ℝ≥0∞) := by
      rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
      exact measure_Ioc_lt_top.ne
    have hB : MemLp B 2 μ :=
      (hv.norm.const_mul 2).add (memLp_indicator_const 2 measurableSet_Iic.nullMeasurableSet _ (Or.inr hfin))
    apply tendsto_toLp_dominated hmD hv hB
    · intro n x hx
      rw [(hFd n x).deriv]
      have e : deriv wallCutoff (N n * x) * N n * f x + wallCutoff (N n * x) * deriv f x -
          deriv f x = deriv wallCutoff (N n * x) * N n * f x +
            (wallCutoff (N n * x) - 1) * deriv f x := by ring
      rw [e]
      obtain ⟨h1, h2⟩ := wallCutoff_mem (N n * x)
      have hsecond : ‖(wallCutoff (N n * x) - 1) * deriv f x‖ ≤ ‖deriv f x‖ := by
        rw [norm_mul, Real.norm_eq_abs (wallCutoff _ - 1), abs_of_nonpos (by linarith)]
        nlinarith [norm_nonneg (deriv f x)]
      have hind : 0 ≤ (Iic (2:ℝ)).indicator (fun _ => 2 * C * M) x :=
        indicator_nonneg (fun _ _ => by positivity) _
      have hfirst : ‖deriv wallCutoff (N n * x) * N n * f x‖ ≤
          (Iic (2:ℝ)).indicator (fun _ => 2 * C * M) x := by
        rcases le_or_gt (N n * x) 2 with hle | hlt
        · have hx2 : x ≤ 2 := by nlinarith [hN n]
          rw [indicator_of_mem (mem_Iic.mpr hx2), norm_mul, norm_mul,
            Real.norm_eq_abs (N n), abs_of_pos (by linarith [hN n])]
          calc ‖deriv wallCutoff (N n * x)‖ * N n * ‖f x‖ ≤ C * N n * (M * x) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_right (hC _) (by linarith [hN n]))
                  (hfx x hx.le) (norm_nonneg _) (by have := hN n; positivity)
            _ = C * M * (N n * x) := by ring
            _ ≤ C * M * 2 := mul_le_mul_of_nonneg_left hle (mul_nonneg hC0 hM0)
            _ = 2 * C * M := by ring
        · rw [wallCutoff_deriv_zero hlt, zero_mul, zero_mul, norm_zero]
          exact hind
      calc ‖deriv wallCutoff (N n * x) * N n * f x + (wallCutoff (N n * x) - 1) * deriv f x‖
          ≤ ‖deriv wallCutoff (N n * x) * N n * f x‖ +
              ‖(wallCutoff (N n * x) - 1) * deriv f x‖ := norm_add_le _ _
        _ ≤ (Iic (2:ℝ)).indicator (fun _ => 2 * C * M) x + ‖deriv f x‖ :=
            add_le_add hfirst hsecond
        _ ≤ B x := by simp only [B]; linarith [norm_nonneg (deriv f x)]
    · intro x hx
      filter_upwards [(ht x hx).eventually_gt_atTop 2] with n hn
      rw [(hFd n x).deriv, wallCutoff_deriv_zero hn, wallCutoff_one hn.le]
      ring
  exact mem_closure_of_tendsto (tF.prodMk_nhds tD)
    (Eventually.of_forall fun n => ⟨F n, hF1 n, hFc n, hFs n, (hmF n).coeFn_toLp,
      (hmD n).coeFn_toLp⟩)


/-- The form bound for one real core function vanishing at the wall. -/
private theorem part_form_bound {V : ℝ → ℝ} {e : ℝ}
    (hform : ∀ w ∈ dirichletFormDomain,
      e * (∫ x, (w.1 x) ^ 2 ∂μ) ≤ (∫ x, (w.2 x) ^ 2 ∂μ) + ∫ x, V x * (w.1 x) ^ 2 ∂μ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (h0 : g 0 = 0) :
    e * (∫ x, (g x) ^ 2 ∂μ) ≤ (∫ x, (deriv g x) ^ 2 ∂μ) + ∫ x, V x * (g x) ^ 2 ∂μ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hu : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hc
  have hv : MemLp (deriv g) 2 μ :=
    (hg1.continuous_deriv le_rfl).memLp_of_hasCompactSupport hc.deriv
  have h := hform _ (vanishing_mem_dirichletFormDomain hg1 hc h0 hu hv)
  dsimp only at h
  have e1 : ∫ x, ((hu.toLp g : H) x) ^ 2 ∂μ = ∫ x, (g x) ^ 2 ∂μ :=
    integral_congr_ae (hu.coeFn_toLp.mono fun x hx => by simp only [hx])
  have e2 : ∫ x, ((hv.toLp (deriv g) : H) x) ^ 2 ∂μ = ∫ x, (deriv g x) ^ 2 ∂μ :=
    integral_congr_ae (hv.coeFn_toLp.mono fun x hx => by simp only [hx])
  have e3 : ∫ x, V x * ((hu.toLp g : H) x) ^ 2 ∂μ = ∫ x, V x * (g x) ^ 2 ∂μ :=
    integral_congr_ae (hu.coeFn_toLp.mono fun x hx => by simp only [hx])
  rw [e1, e2, e3] at h
  exact h

/-- The form bound for a complex core vector: the quadratic form of `H_V` on the core
is the sum of the real forms of the real and imaginary parts. -/
private theorem core_form_bound {V : ℝ → ℝ}
    (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) (hVr : MemLp V ∞ μ) {e : ℝ}
    (hform : ∀ w ∈ dirichletFormDomain,
      e * (∫ x, (w.1 x) ^ 2 ∂μ) ≤ (∫ x, (w.2 x) ^ 2 ∂μ) + ∫ x, V x * (w.1 x) ^ 2 ∂μ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hφ0 : φ 0 = 0)
    {a b : HalfLineSpace} (ha : (a : ℝ → ℂ) =ᵐ[halfLineMeasure] φ)
    (hb : (b : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => -deriv (deriv φ) x) :
    e * ‖a‖ ^ 2 ≤ (@inner ℂ HalfLineSpace _ a (PaperGreen.potential V hV a + b)).re := by
  let φr : ℝ → ℝ := fun x => (φ x).re
  let φi : ℝ → ℝ := fun x => (φ x).im
  have hr : ContDiff ℝ ∞ φr := Complex.reCLM.contDiff.comp hφ
  have hi : ContDiff ℝ ∞ φi := Complex.imCLM.contDiff.comp hφ
  have hrc : HasCompactSupport φr := hc.comp_left (g := Complex.re) Complex.zero_re
  have hic : HasCompactSupport φi := hc.comp_left (g := Complex.im) Complex.zero_im
  have dr : deriv φr = fun x => (deriv φ x).re := by
    funext x
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hφ.differentiable (by simp) x).hasDerivAt)).deriv
  have di : deriv φi = fun x => (deriv φ x).im := by
    funext x
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
      ((hφ.differentiable (by simp) x).hasDerivAt)).deriv
  have Br := part_form_bound hform hr hrc (by simp [φr, hφ0])
  have Bi := part_form_bound hform hi hic (by simp [φi, hφ0])
  simp only [dr] at Br
  simp only [di] at Bi
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have int_sq {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable (fun x => g x ^ 2) μ :=
    ((hg.fun_pow 2).integrable_of_hasCompactSupport
      (hgc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))).integrableOn
  have intV {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable (fun x => V x * g x ^ 2) μ :=
    (int_sq hg hgc).mul_of_top_right hVr
  have cdr : Continuous fun x => (deriv φ x).re := Complex.continuous_re.comp hφ'.continuous
  have cdi : Continuous fun x => (deriv φ x).im := Complex.continuous_im.comp hφ'.continuous
  have sdr : HasCompactSupport fun x => (deriv φ x).re :=
    hc.deriv.comp_left (g := Complex.re) Complex.zero_re
  have sdi : HasCompactSupport fun x => (deriv φ x).im :=
    hc.deriv.comp_left (g := Complex.im) Complex.zero_im
  have I1 : ‖a‖ ^ 2 = (∫ x, φr x ^ 2 ∂μ) + ∫ x, φi x ^ 2 ∂μ := by
    have h1 : @inner ℂ HalfLineSpace _ a a = ((∫ x, (φr x ^ 2 + φi x ^ 2) ∂μ : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      rw [hx, RCLike.inner_apply', ← Complex.normSq_eq_conj_mul_self]
      congr 1
      simp [φr, φi, Complex.normSq_apply, sq]
    have hn : ‖a‖ ^ 2 = (@inner ℂ HalfLineSpace _ a a).re := norm_sq_eq_re_inner (𝕜 := ℂ) a
    rw [hn, h1, Complex.ofReal_re, integral_add (int_sq hr.continuous hrc) (int_sq hi.continuous hic)]
  have I2 : (@inner ℂ HalfLineSpace _ a b).re =
      (∫ x, (deriv φ x).re ^ 2 ∂μ) + ∫ x, (deriv φ x).im ^ 2 ∂μ := by
    have h1 : @inner ℂ HalfLineSpace _ a b =
        ∫ x, star (φ x) * (-deriv (deriv φ) x) ∂halfLineMeasure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha, hb] with x hx hy
      rw [hx, hy, RCLike.inner_apply']
      rfl
    rw [h1, halfLine_dirichlet_energy hφ hc hφ0, Complex.ofReal_re,
      ← integral_add (int_sq cdr sdr) (int_sq cdi sdi)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [Complex.normSq_apply, sq]
  have I3 : (@inner ℂ HalfLineSpace _ a (PaperGreen.potential V hV a)).re =
      (∫ x, V x * φr x ^ 2 ∂μ) + ∫ x, V x * φi x ^ 2 ∂μ := by
    have h1 : @inner ℂ HalfLineSpace _ a (PaperGreen.potential V hV a) =
        ((∫ x, (V x * φr x ^ 2 + V x * φi x ^ 2) ∂μ : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [ha, PaperGreen.potential_ae V hV a] with x hx hp
      rw [hp, hx, RCLike.inner_apply']
      have hm : conj (φ x) * φ x = ((φr x ^ 2 + φi x ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self]
        congr 1
        simp [φr, φi, Complex.normSq_apply, sq]
      calc conj (φ x) * ((V x : ℂ) * φ x) = (V x : ℂ) * (conj (φ x) * φ x) := by ring
        _ = _ := by rw [hm]; push_cast; ring
    rw [h1, Complex.ofReal_re, integral_add (intV hr.continuous hrc) (intV hi.continuous hic)]
  rw [inner_add_right, Complex.add_re, I1, I2, I3]
  linarith

private theorem core_closable {V : ℝ → ℝ}
    (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) :
    ((PaperGreen.potential V hV).toLinearMap +ᵥ dirichletCoreOperator).IsClosable := by
  apply boundedPerturbation_closable
  have hh := halfLineCoreHamiltonian_closable 0 0
  simpa [halfLineCoreHamiltonian, halfLinePotential] using hh

private theorem hamiltonian_graph_eq {V : ℝ → ℝ}
    (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) :
    (PaperGreen.hamiltonian V hV).graph =
      ((PaperGreen.potential V hV).toLinearMap +ᵥ dirichletCoreOperator).graph.topologicalClosure := by
  rw [PaperGreen.hamiltonian_eq_closure, (core_closable hV).graph_closure_eq_closure_graph]

/-- **Form bound on the operator domain.** If the real Dirichlet form of a bounded real
potential is bounded below by `e` on the form domain, then `Re⟨u, H_V u⟩ ≥ e‖u‖²` on the
whole domain of the self-adjoint operator `H_V`. The bound holds on the smooth core by
`core_form_bound` and extends to the domain by graph closure. -/
theorem hamiltonian_form_lower_bound {V : ℝ → ℝ}
    (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) (hVr : MemLp V ∞ μ) {e : ℝ}
    (hform : ∀ w ∈ dirichletFormDomain,
      e * (∫ x, (w.1 x) ^ 2 ∂μ) ≤ (∫ x, (w.2 x) ^ 2 ∂μ) + ∫ x, V x * (w.1 x) ^ 2 ∂μ)
    (u : (PaperGreen.hamiltonian V hV).domain) :
    e * ‖(u : HalfLineSpace)‖ ^ 2 ≤
      (@inner ℂ HalfLineSpace _ (u : HalfLineSpace) (PaperGreen.hamiltonian V hV u)).re := by
  have hS : IsClosed {p : HalfLineSpace × HalfLineSpace |
      e * ‖p.1‖ ^ 2 ≤ (@inner ℂ HalfLineSpace _ p.1 p.2).re} :=
    isClosed_le (continuous_const.mul (continuous_fst.norm.pow 2))
      (Complex.continuous_re.comp (continuous_fst.inner continuous_snd))
  have hcore : ∀ p ∈ (((PaperGreen.potential V hV).toLinearMap +ᵥ dirichletCoreOperator).graph :
      Set (HalfLineSpace × HalfLineSpace)), p ∈ {p : HalfLineSpace × HalfLineSpace |
        e * ‖p.1‖ ^ 2 ≤ (@inner ℂ HalfLineSpace _ p.1 p.2).re} := by
    intro p hp
    obtain ⟨x, hx, hTx⟩ :=
      ((PaperGreen.potential V hV).toLinearMap +ᵥ dirichletCoreOperator).mem_graph_iff.mp hp
    have hx' : (x : HalfLineSpace) = p.1 := hx
    have hTx' : PaperGreen.potential V hV x + dirichletCoreOperator x = p.2 := hTx
    obtain ⟨φ, hφ, hc, hφ0, ha, hb⟩ := dirichletCoreOperator_spec x
    show e * ‖p.1‖ ^ 2 ≤ (@inner ℂ HalfLineSpace _ p.1 p.2).re
    rw [← hx', ← hTx']
    exact core_form_bound hV hVr hform hφ hc hφ0 ha hb
  have hu : ((u : HalfLineSpace), PaperGreen.hamiltonian V hV u) ∈
      ((PaperGreen.potential V hV).toLinearMap +ᵥ dirichletCoreOperator).graph.topologicalClosure := by
    rw [← hamiltonian_graph_eq hV]
    exact (PaperGreen.hamiltonian V hV).mem_graph u
  have hu' : ((u : HalfLineSpace), PaperGreen.hamiltonian V hV u) ∈
      closure (((PaperGreen.potential V hV).toLinearMap +ᵥ dirichletCoreOperator).graph :
        Set (HalfLineSpace × HalfLineSpace)) := hu
  have hmem := closure_minimal hcore hS hu'
  exact hmem

open OperatorResolvent in
/-- **Proposition 4.10, minimality.** For all large heights the capped ground energy
`e_q = k_q²` is the minimum of the spectrum of the self-adjoint capped Hamiltonian. -/
theorem capped_ground_spectrum_min (B : ProfileModel.Barrier) {vc : ℝ} {k : ℝ → ℝ}
    (g : B.CappedGround vc k) :
    ∀ᶠ q in atTop,
      (((k q) ^ 2 : ℝ) : ℂ) ∈ opSpectrum (PaperGreen.cappedHamiltonian B vc q) ∧
      ∀ z ∈ opSpectrum (PaperGreen.cappedHamiltonian B vc q), z.im = 0 ∧ (k q) ^ 2 ≤ z.re := by
  filter_upwards [physical_form_minimizer B g, PaperGreen.capped_eigenvector B g,
    MovingGreen.cappedVector_norm B g] with q hmin heig hnorm
  obtain ⟨_, _, _, _, _, _, hform⟩ := hmin
  let A := PaperMeasurableTransfer.realization (PaperGreen.cappedPotential_memLp B vc q)
  have hlow : ∀ u : (A.op).domain, (k q) ^ 2 * ‖(u : HalfLineSpace)‖ ^ 2 ≤
      (@inner ℂ HalfLineSpace _ (u : HalfLineSpace) (A.op u)).re :=
    hamiltonian_form_lower_bound (PaperGreen.cappedPotential_memLp B vc q)
      (cap_potential_bounded B vc q) hform
  obtain ⟨v, hv, Hv⟩ := (PaperGreen.cappedHamiltonian B vc q).mem_graph_iff.mp heig
  have hv' : (v : HalfLineSpace) = MovingGreen.cappedVector B vc k q := hv
  have hv0 : (v : HalfLineSpace) ≠ 0 := by
    rw [hv']
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have heig' : A.op v = (((k q) ^ 2 : ℝ) : ℂ) • (v : HalfLineSpace) := by
    rw [hv']
    exact Hv
  exact opSpectrum_min A hlow v hv0 heig'

open OperatorResolvent PoschlSeries PoschlTeller in
/-- **Lemma 8.5, minimality.** The crest-capped ground energy is the minimum of the
spectrum of the crest-capped Hamiltonian. -/
theorem crest_ground_spectrum_min {q B eig : ℝ} {u v : ℝ → ℝ}
    (h : CappedGroundRealization q B eig u v) :
    (eig : ℂ) ∈ opSpectrum (crestHamiltonian q B) ∧
      ∀ z ∈ opSpectrum (crestHamiltonian q B), z.im = 0 ∧ eig ≤ z.re := by
  obtain ⟨⟨U, _, hU1, hUg⟩, _, hpair⟩ := h
  let hV := (crestPotential_memLp q B).ofReal (K := ℂ)
  let A := PaperMeasurableTransfer.realization hV
  have h00 : ((0 : H), (0 : H)) ∈ dirichletFormDomain :=
    subset_closure ⟨0, contDiff_const, HasCompactSupport.zero,
      fun x hx => by simp [tsupport] at hx,
      Lp.coeFn_zero ℝ 2 μ, by simpa using Lp.coeFn_zero ℝ 2 μ⟩
  have z0 : ∫ x, ((0 : H) x) ^ 2 ∂μ = 0 := by
    have h : ∀ᵐ x ∂μ, ((0 : H) x) ^ 2 = (0 : ℝ) :=
      (Lp.coeFn_zero ℝ 2 μ).mono fun x hx => by rw [hx]; simp
    rw [integral_congr_ae h, integral_zero]
  have zV : ∫ x, cappedPotential q B x * ((0 : H) x) ^ 2 ∂μ = 0 := by
    have h : ∀ᵐ x ∂μ, cappedPotential q B x * ((0 : H) x) ^ 2 = (0 : ℝ) :=
      (Lp.coeFn_zero ℝ 2 μ).mono fun x hx => by rw [hx]; simp
    rw [integral_congr_ae h, integral_zero]
  have hform : ∀ w ∈ dirichletFormDomain, eig * (∫ x, (w.1 x) ^ 2 ∂μ) ≤
      (∫ x, (w.2 x) ^ 2 ∂μ) + ∫ x, cappedPotential q B x * (w.1 x) ^ 2 ∂μ := by
    intro w hw
    have h := hpair w hw _ h00
    dsimp only at h
    rw [z0, zV, add_zero, add_zero, add_zero] at h
    exact h
  have hlow := hamiltonian_form_lower_bound hV (crestPotential_memLp q B) hform
  obtain ⟨v, hv, Hv⟩ := (crestHamiltonian q B).mem_graph_iff.mp hUg
  have hv' : (v : HalfLineSpace) = U := hv
  have hv0 : (v : HalfLineSpace) ≠ 0 := by
    rw [hv']
    intro h
    rw [h, norm_zero] at hU1
    exact zero_ne_one hU1
  have heig' : A.op v = (eig : ℂ) • (v : HalfLineSpace) := by
    rw [hv']
    exact Hv
  exact opSpectrum_min A hlow v hv0 heig'

open OperatorResolvent PoschlSeries PoschlTeller in
/-- For every `c > 0` and all large heights, the crest-capped preparation is a normalized
ground state whose energy is the minimum of the spectrum. -/
theorem exists_crest_ground_spectrum_min {c : ℝ} (hc : 0 < c) :
    ∃ eig : ℝ → ℝ, ∃ u v : ℝ → ℝ → ℝ, ∀ᶠ q : ℝ in atTop,
      CappedPreparation q (log (c * q)) (eig q) (CapShooting.energyUpper c) (u q) (v q) ∧
      CappedGroundRealization q (log (c * q)) (eig q) (u q) (v q) ∧
      (eig q : ℂ) ∈ opSpectrum (crestHamiltonian q (log (c * q))) ∧
      ∀ z ∈ opSpectrum (crestHamiltonian q (log (c * q))), z.im = 0 ∧ eig q ≤ z.re := by
  obtain ⟨eig, u, v, h⟩ := exists_capped_ground_realization hc
  exact ⟨eig, u, v, h.mono fun q hq => ⟨hq.1, hq.2, crest_ground_spectrum_min hq.2⟩⟩

end ABCFormal.PaperCriteriaForm
