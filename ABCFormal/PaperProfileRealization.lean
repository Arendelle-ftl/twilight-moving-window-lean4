import ABCFormal.PaperCriteriaProfile
import ABCFormal.MovingTwilight

/-! The finite partition in the paper determines one open Hamiltonian, both
classical actions and both preparations, with pointwise agreement on the closed
barrier. No values of the input profile outside the prescribed interval enter. -/

noncomputable section
namespace ABCFormal.PaperProfileRealization
open Set Filter MeasureTheory ProfileModel ProfileModel.Barrier
open MovingGreen MovingWindow ProfilePoleCap
open scoped Topology Interval

/-- Pointwise realization for a finite partition with the value at each left
endpoint prescribed by the corresponding continuous cell. The upper bound is
already a consequence of finite piecewise continuity. -/
theorem barrier_of_cells (U : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (start : x 0 = 0) (stop : x n = d)
    (ordered : ∀ i < n, x i < x (i+1))
    (cells : ∀ i < n, ∃ f : ℝ → ℝ, ContinuousOn f (Icc (x i) (x (i+1))) ∧
      EqOn f U (Ico (x i) (x (i+1))))
    (nonneg : ∀ t ∈ Icc 0 d, 0 ≤ U t)
    (mass : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ d → 0 < ∫ y in s..t, U y) :
    ∃ B : Barrier, B.a = a ∧ B.d = d ∧ EqOn B.U U (Icc 0 d) ∧
      (∀ q t, MovingEvolution.profilePotential B q t =
        (Icc a (a+d)).indicator (fun y => q^2*U (y-a)) t) ∧
      (∀ q, B.action q = q * ∫ y in (0:ℝ)..d, Real.sqrt (U y)) ∧
      (∀ (P : ℝ → ℂ) q, B.resonanceAction P q =
        ∫ y in (0:ℝ)..d, Real.sqrt (q^2*U y-((P q)^2).re)) := by
  obtain ⟨V, hV, hVU⟩ := PaperCriteriaProfile.finiteProfile_of_cells x U n
    (fun i hi => (ordered i hi).le) cells
  rw [start, stop] at hVU
  have hInt (g : ℝ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d) :
      (∫ y in s..t, g (V y)) = ∫ y in s..t, g (U y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hst] at hy
    exact congrArg g (hVU ⟨hs.trans hy.1, hy.2.trans ht⟩)
  let B := Barrier.ofProfile a d V ha hd hV
    (fun y hy => (hVU hy).symm ▸ nonneg y hy)
    (fun s t hs hst ht => (hInt id hs hst.le ht).symm ▸ mass s t hs hst ht)
  refine ⟨B, rfl, rfl, hVU, ?_, ?_, ?_⟩
  · intro q t
    change (Icc a (a+d)).indicator (fun y => q^2*V (y-a)) t = _
    by_cases ht : t ∈ Icc a (a+d)
    · have hy : t-a ∈ Icc 0 d := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      simp only [indicator_of_mem ht, hVU hy]
    · simp only [indicator_of_notMem ht]
  · exact fun q => congrArg (q * ·) (hInt Real.sqrt le_rfl hd.le le_rfl)
  · exact fun P q => hInt (fun v => Real.sqrt (q^2*v-((P q)^2).re)) le_rfl hd.le le_rfl

/-- The same realization of the input potential and the same first pole enter
the action theorem for arbitrary overlap data and the exact unitary theorem for
the two normalized preparations. The denominator of the width cost uses the
input U directly. -/
theorem unitary_twilight_of_cells (U : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) {a d vc : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hvc : 0 < vc) (start : x 0 = 0) (stop : x n = d)
    (ordered : ∀ i < n, x i < x (i+1))
    (cells : ∀ i < n, ∃ f : ℝ → ℝ, ContinuousOn f (Icc (x i) (x (i+1))) ∧
      EqOn f U (Ico (x i) (x (i+1))))
    (nonneg : ∀ t ∈ Icc 0 d, 0 ≤ U t)
    (mass : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ d → 0 < ∫ y in s..t, U y) :
    ∃ B : Barrier, B.a = a ∧ B.d = d ∧ EqOn B.U U (Icc 0 d) ∧
      (∀ q t, MovingEvolution.profilePotential B q t =
        (Icc a (a+d)).indicator (fun y => q^2*U (y-a)) t) ∧
      ∃ (P : ℝ → ℂ) (k : ℝ → ℝ), B.GroundPole P ∧ B.CappedGround vc k ∧
        Tendsto (fun q => Real.log (1/Gamma P q) /
          (q * ∫ y in (0:ℝ)..d, Real.sqrt (U y))) atTop (𝓝 2) ∧
        (∀ (J : ℝ → ℂ → ℂ) {j : ℝ}, 0 < j →
          Tendsto (fun q => ‖J q (P q)‖/‖J q 0‖) atTop (𝓝 j) →
          (∀ᶠ q in atTop, ∀ X : ℝ, (3 < X ∧ B.poleNorm P J q*Real.exp (-X/2) =
            B.tailNorm J q*(Gamma P q/X)^(3/2:ℝ)) ↔ X = B.twilight P J q) ∧
          Tendsto (fun q => B.twilight P J q /
            (q * ∫ y in (0:ℝ)..d, Real.sqrt (U y))) atTop (𝓝 10) ∧
          Tendsto (fun q => B.twilight P J q /
            (∫ y in (0:ℝ)..d, Real.sqrt (q^2*U y-((P q)^2).re))) atTop (𝓝 10)) ∧
        UnitaryTwilight B P (fun _ => boxedVector B) B.boxedSource B.multiplier ∧
        UnitaryTwilight B P (cappedVector B vc k) (B.groundSource vc k)
          (B.capMultiplier (fun q => (k q)^2) (fun q => rootH vc q (k q))) := by
  obtain ⟨B, wa, wd, hU, hV, hA, hR⟩ :=
    barrier_of_cells U x n ha hd start stop ordered cells nonneg mass
  obtain ⟨P, k, hP, hk, box, cap⟩ := exact_unitary_twilight B vc hvc
  refine ⟨B, wa, wd, hU, hV, P, k, hP, hk, ?_, ?_, box, cap⟩
  · exact (B.log_width hP).congr fun q => by rw [hA q]
  · intro J j hj hJ
    obtain ⟨root, law, resonance⟩ := B.source_twilight hP J hj hJ
    exact ⟨root, law.congr (fun q => by rw [hA q]),
      resonance.congr (fun q => by rw [hR P q])⟩

open ProfileTransfer ProfileBasis in
/-- Uniform real-column bounds used in the Robin matching lemma. In
particular the Dirichlet-column slope at the exit is strictly positive, even
when the original profile has turning points. -/
theorem robin_column_bounds (B : Barrier) (M vc : ℝ) :
    ∀ᶠ q in atTop, ∀ k ∈ Icc 0 M,
      (∀ x ∈ Icc 0 B.d, c B.finite q x/2 ≤ n B.finite q k x ∧
        n B.finite q k x ≤ 2*c B.finite q x ∧ 0 ≤ s B.finite q k x) ∧
      B.K q/2 ≤ dn B.finite q k B.d ∧ 0 < ds B.finite q k B.d ∧
      0 < leftN B.finite B.d vc q k ∧ 0 < leftL B.finite B.d vc q k := by
  let H := B.finite
  have hp q x (hx : x ∈ Icc 0 B.d) := zero_lt_one.trans_le ((positive_monotone H B.nonneg q).1 x hx)
  have hu := ProfileEnergy.uniform_energy B.width_pos.le
    (ProfilePropagation.neumann_pair (D:=B.d) H) hp
    (fun q => (positive_monotone H B.nonneg q).2.2.1)
    (fun _ hu _ ht hut => ratio_tendsto H B.nonneg B.full hu.1 hut ht.2)
    (M^2) (1/2) (by norm_num)
  have hbase := uniform_neumann_positive (b := M) H B.width_pos B.nonneg B.full
  filter_upwards [hu, hbase, B.K_top.eventually_gt_atTop 0] with q hcomp hbound hK
  intro k hk
  have hz : ‖(k:ℂ)^2‖ ≤ M^2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk.1]
    exact pow_le_pow_left₀ hk.1 hk.2 2
  have bounds (x : ℝ) (hx : x ∈ Icc 0 B.d) :
      c H q x/2 ≤ n H q k x ∧ n H q k x ≤ 2*c H q x := by
    have h := (hcomp _ hz x hx).1
    change ‖(neumann H q).y ((k:ℂ)^2) x/(c H q x:ℂ)-1‖ < 1/2 at h
    rw [← (real_columns H q k hx.1).1, ← Complex.ofReal_div,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h
    have hlo : 1/2 ≤ n H q k x/c H q x := by linarith [h.1]
    have hup : n H q k x/c H q x ≤ 2 := by linarith [h.2]
    exact ⟨by linarith [(le_div_iff₀ (hp q x hx)).mp hlo], (div_le_iff₀ (hp q x hx)).mp hup⟩
  have npos (t : ℝ) (ht : t ∈ Icc 0 B.d) := (half_pos (hp q t ht)).trans_le (bounds t ht).1
  have snonneg (x : ℝ) (hx : x ∈ Icc 0 B.d) : 0 ≤ s H q k x := by
    have cn : Continuous (n H q k) := Complex.continuous_re.comp ((neumann H q).cy _)
    have cs : Continuous (s H q k) := Complex.continuous_re.comp ((dirichlet H q).cy _)
    have ns (t : ℝ) (ht : t ∈ Icc 0 x) := npos t ((Icc_subset_Icc_right hx.2) ht)
    have dn' (t : ℝ) : HasDerivWithinAt (n H q k) (dn H q k t) (Ioi t) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (((neumann H q).dy _ t).mono Ioi_subset_Ici_self)
    have ds' (t : ℝ) : HasDerivWithinAt (s H q k) (ds H q k t) (Ioi t) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (((dirichlet H q).dy _ t).mono Ioi_subset_Ici_self)
    have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
      (f := fun t => s H q k t/n H q k t) (f' := fun t => 1/(n H q k t)^2)
      (cs.continuousOn.div cn.continuousOn (fun t ht => (ns t ht).ne'))
      (fun t ht => ((ds' t).div (dn' t) (ns t (Ioo_subset_Icc_self ht)).ne').congr_deriv
        (by rw [mul_comm (ds H q k t), real_det H q k ht.1.le]))
      ((continuousOn_const.div (cn.pow 2).continuousOn
        (fun t ht => pow_ne_zero _ (ns t ht).ne')).intervalIntegrable_of_Icc hx.1)
    have hzero : 0 ≤ ∫ t in (0:ℝ)..x, 1/(n H q k t)^2 :=
      intervalIntegral.integral_nonneg hx.1 (fun t _ => by positivity)
    have hs0 : s H q k 0 = 0 := by simp [s,(dirichlet_initial H _ _).1]
    rw [he] at hzero
    rw [hs0, zero_div, sub_zero] at hzero
    simpa only [div_mul_cancel₀ _ (npos x hx).ne'] using mul_nonneg hzero (npos x hx).le
  have he : B.d ∈ Icc 0 B.d := right_mem_Icc.mpr B.width_pos.le
  have hdn := (hbound k hk).2
  have hdpos : 0 < dn H q k B.d := (half_pos hK).trans hdn
  have hw := real_det H q k B.width_pos.le
  have hdsp : 0 < ds H q k B.d := by
    apply pos_of_mul_pos_right (a := n H q k B.d) _ (npos _ he).le
    linarith [mul_nonneg (snonneg _ he) hdpos.le]
  have hr := Real.sqrt_nonneg (q^2*vc-k^2)
  exact ⟨fun t ht => ⟨(bounds t ht).1, (bounds t ht).2, snonneg t ht⟩,
    hdn.le, hdsp, add_pos_of_pos_of_nonneg hdpos (mul_nonneg hr (npos _ he).le),
    add_pos_of_pos_of_nonneg hdsp (mul_nonneg hr (snonneg _ he))⟩

end ABCFormal.PaperProfileRealization
