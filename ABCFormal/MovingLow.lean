import ABCFormal.MovingLowWidth
import ABCFormal.MovingLowFrequency
import Twilight.CandidateDensityResidue

/-! Exclusion of spurious compact-energy poles and uniform lower bounds at depth
twice the first energy width. -/
noncomputable section
namespace ABCFormal.MovingLow
open Complex Metric Set Filter ProfileModel ProfileBox
open scoped Topology
variable (B : Barrier)

private def momentum (s : Bool) (z : ℂ) := if s then -rootEnergy z else rootEnergy z

private theorem mom_sq (s : Bool) (z : ℂ) : momentum s z ^ 2 = z := by
  cases s <;> simp [momentum, rootEnergy]

private def bad (P : ℝ→ℂ) (M c : ℝ) (s : Bool) (q : ℝ) (z : ℂ) :=
  z.re∈Icc 0 M ∧ -2*Barrier.Gamma P q≤z.im ∧ z.im≤0 ∧
  ((B.jost q (momentum s z)=0 ∧ momentum s z≠P q) ∨
   (z.im= -2*Barrier.Gamma P q ∧ B.K q*‖B.jost q (momentum s z)‖<c))

private theorem exclude (P : ℝ→ℂ) (hP : B.GroundPole P) (M : ℝ) (s : Bool) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ q in atTop, ∀ z, ¬bad B P M c s q z := by
  classical
  by_contra H
  let eps := fun n : ℕ => 1/((n:ℝ)+1)
  have ep (n : ℕ) : 0<eps n := by dsimp [eps]; positivity
  have witnesses (n : ℕ) : ∃ q : ℝ, n≤q ∧ ∃ z, bad B P M (eps n) s q z := by
    by_contra! hn
    exact H ⟨eps n,ep n,eventually_atTop.mpr ⟨n,hn⟩⟩
  choose q hqn z Hbad using witnesses
  obtain ⟨e,he,φ,hφ,heφ⟩ := isCompact_Icc.tendsto_subseq (x:=fun n => (z n).re)
    (fun n => (Hbad n).1)
  let Q := q ∘ φ
  let Z := z ∘ φ
  let U := fun j => momentum s (Z j)
  let p := if s then -Real.sqrt e else Real.sqrt e
  let F := 4*(freq B.a)^3/B.a
  have ha := B.well_pos
  have hf := freq_pos ha
  have hF : 0<F := by dsimp [F]; positivity
  have HQ : Tendsto Q atTop atTop :=
    (tendsto_atTop_mono hqn (tendsto_natCast_atTop_atTop (R:=ℝ))).comp hφ.tendsto_atTop
  have hbad (j : ℕ) := Hbad (φ j)
  have Hwidth : Tendsto (fun j => B.K (Q j)^2*Barrier.Gamma P (Q j)) atTop (𝓝 F) :=
    hP.width.comp HQ
  have hp0 := ((continuous_im.tendsto _).comp ((hP.near.comp HQ).pow 2)).const_mul (-2:ℝ)
  have hG : Tendsto (fun j => Barrier.Gamma P (Q j)) atTop (𝓝 0) := by
    simpa [Barrier.Gamma,Function.comp_def,←Complex.ofReal_pow] using hp0
  have hIm : Tendsto (fun j => (Z j).im) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa [Q, Function.comp_def] using hG.const_mul (-2:ℝ))
      tendsto_const_nhds (.of_forall fun j => (hbad j).2.1)
      (.of_forall fun j => (hbad j).2.2.1)
  have hRe : Tendsto (fun j => (Z j).re) atTop (𝓝 e) := heφ
  have hZ : Tendsto Z atTop (𝓝 (e:ℂ)) := by
    have hh := ((continuous_ofReal.tendsto _).comp hRe).add
      (((continuous_ofReal.tendsto _).comp hIm).mul_const I)
    simpa only [Function.comp_def,Complex.re_add_im,ofReal_zero,zero_mul,add_zero] using hh
  have hroot : rootEnergy (e:ℂ)=(Real.sqrt e:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow he.1,rootEnergy]; push_cast; rfl
  have hrootlim := (rootEnergy_regular (z:=(e:ℂ)) he.1).tendsto.comp hZ
  rw [hroot] at hrootlim
  have hU : Tendsto U atTop (𝓝 (p:ℂ)) := by
    cases s
    · simpa [U,momentum,p,Function.comp_def] using hrootlim
    · simpa [U,momentum,p,Function.comp_def] using hrootlim.neg
  have hsmall : Tendsto (fun j => (B.K (Q j):ℂ)*B.jost (Q j) (U j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    filter_upwards [(B.K_top.comp HQ).eventually_gt_atTop 0] with j hk
    change 0 < B.K (Q j) at hk
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    rcases (hbad j).2.2.2 with h|h
    · change B.K (Q j)*‖B.jost (Q j) (U j)‖≤eps (φ j)
      rw [show B.jost (Q j) (U j)=0 from h.1,norm_zero,mul_zero]
      exact (ep _).le
    · exact h.2.le
  obtain ⟨hpn,hs,hwidth⟩ := approximate_width B HQ hU hsmall
  have eqsq (j : ℕ) : U j^2=Z j := mom_sq _ _
  simp only [eqsq] at hwidth
  have hl : 0≤4*p^3/B.a :=
    ge_of_tendsto hwidth (.of_forall fun j => mul_nonneg (sq_nonneg _) (mul_nonneg_of_nonpos_of_nonpos (by norm_num : (-2:ℝ)≤0) (show (Z j).im≤0 from (hbad j).2.2.1)))
  have hu : 4*p^3/B.a≤4*F := by
    apply le_of_tendsto_of_tendsto hwidth (Hwidth.const_mul 4)
    filter_upwards with j
    calc _ ≤ B.K (Q j)^2*(4*Barrier.Gamma P (Q j)) := by
               apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
               have h : -2*Barrier.Gamma P (Q j) ≤ (Z j).im := (hbad j).2.1
               linarith
         _ = _ := by ring
  have hp1 := first_frequency B.well_pos hpn hs hl hu
  rw [hp1] at hwidth hU
  change Tendsto _ atTop (𝓝 F) at hwidth
  have hdiff := hwidth.sub (Hwidth.const_mul 4)
  have hne := hdiff.eventually_ne (show F-4*F≠0 by linarith)
  obtain ⟨r,hr,huniq⟩ := hP.simple
  obtain ⟨j,hj,hBall,hnu,hk⟩ := (hne.and ((hU.eventually (closedBall_mem_nhds _ hr)).and
    ((HQ.eventually huniq).and (hU.eventually_ne (ofReal_ne_zero.mpr hf.ne'))))).exists
  rcases (hbad j).2.2.2 with hb|hb
  · exact hb.2 (hnu.2.2.2.2.2 (U j) hBall hk (((B.jost_near (Q j) hk).eq_of_nhds).trans hb.1))
  · apply hj
    rw [show (Z j).im= -2*Barrier.Gamma P (Q j) from hb.1]; ring

/-- Both real-to-complex continuations are bounded below by c/K on the lower
edge. In the entire compact part of the strip the only allowed zero is the
first outgoing pole. -/
theorem compact_strip {P : ℝ→ℂ} (hP : B.GroundPole P) (M : ℝ) :
    (∃ c : ℝ, 0<c ∧ ∀ᶠ q in atTop, ∀ z : ℂ, 0≤z.re → z.re≤M →
      z.im= -2*Barrier.Gamma P q →
      c≤B.K q*‖B.jost q (rootEnergy z)‖ ∧ c≤B.K q*‖B.jost q (-rootEnergy z)‖) ∧
    (∀ᶠ q in atTop, ∀ z : ℂ, 0≤z.re → z.re≤M → -2*Barrier.Gamma P q≤z.im → z.im≤0 →
      (B.jost q (rootEnergy z)=0 → z=(P q)^2) ∧ B.jost q (-rootEnergy z)≠0) := by
  obtain ⟨c,hc,hc'⟩ := exclude B P hP M false
  obtain ⟨d,hd,hd'⟩ := exclude B P hP M true
  obtain ⟨_,_,hP'⟩ := hP.simple
  constructor
  · refine ⟨min c d,lt_min hc hd,?_⟩
    filter_upwards [hc',hd',hP'] with q h1 h2 hp
    intro z h0 hM hi
    have hG : 0≤Barrier.Gamma P q := by
      dsimp [Barrier.Gamma]; rw [pow_two,Complex.mul_im]
      nlinarith [mul_neg_of_pos_of_neg hp.2.1 hp.2.2.1]
    have hh : z.im≤0 := by linarith
    constructor
    · apply (min_le_left ..).trans
      exact le_of_not_gt fun h => h1 z ⟨⟨h0,hM⟩,hi.ge,hh,Or.inr ⟨hi,h⟩⟩
    · apply (min_le_right ..).trans
      exact le_of_not_gt fun h => h2 z ⟨⟨h0,hM⟩,hi.ge,hh,Or.inr ⟨hi,h⟩⟩
  · filter_upwards [hc',hd',hP'] with q h1 h2 hp
    intro z h0 hM hlo hhi
    constructor
    · intro h
      have he : rootEnergy z=P q := by
        by_contra hn
        exact h1 z ⟨⟨h0,hM⟩,hlo,hhi,Or.inl ⟨h,hn⟩⟩
      rw [← he]; exact (Twilight.energySqrt_sq z).symm
    · intro h
      have he : -rootEnergy z=P q := by
        by_contra hn
        exact h2 z ⟨⟨h0,hM⟩,hlo,hhi,Or.inl ⟨h,hn⟩⟩
      have hz : z=(P q)^2 := by rw [←he,neg_sq]; exact (Twilight.energySqrt_sq z).symm
      have hrt : rootEnergy z=P q := hz ▸ Twilight.energySqrt_sq_of_re_pos hp.2.1
      have := congrArg re (hrt ▸ he)
      simp only [neg_re] at this
      linarith [hp.2.1]

end ABCFormal.MovingLow
