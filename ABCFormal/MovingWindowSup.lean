import ABCFormal.MovingWindowScale

/-! Supremum formulation on a moving time interval and inclusion of the
envelope crossing in that interval. -/
noncomputable section
namespace ABCFormal.MovingWindow
open Filter Set ProfileBox ProfileModel
open scoped Topology

def ratioValues (W : ℝ→ℝ→Prop) (E N : ℝ→ℝ→ℝ) (q : ℝ) : Set ℝ :=
  {r | ∃ t, W q t ∧ r=E q t/N q t}

def windowSup (W : ℝ→ℝ→Prop) (E N : ℝ→ℝ→ℝ) (q : ℝ) :=
  sSup (ratioValues W E N q)

theorem sup_of_estimate {W : ℝ→ℝ→Prop} {E N : ℝ→ℝ→ℝ}
    (hE : ∀ᶠ q in atTop, ∀ t, W q t → 0≤E q t)
    (hN : ∀ᶠ q in atTop, ∀ t, W q t → 0≤N q t)
    (h : ∀ ε : ℝ, 0<ε → ∀ᶠ q in atTop, ∀ t, W q t → E q t≤ε*N q t) :
    (∀ᶠ q in atTop, BddAbove (ratioValues W E N q)) ∧
    Tendsto (windowSup W E N) atTop (𝓝 0) := by
  have upper (ε : ℝ) (he : 0<ε) : ∀ᶠ q in atTop, ∀ r∈ratioValues W E N q, r≤ε := by
    filter_upwards [hN,h ε he] with q hN' h' r hr
    obtain ⟨t,ht,rfl⟩ := hr
    rcases eq_or_lt_of_le (hN' t ht) with hn|hn
    · simp only [←hn,div_zero]; exact he.le
    · exact (div_le_iff₀ hn).mpr (h' t ht)
  constructor
  · exact (upper 1 one_pos).mono fun q hq => ⟨1,fun r hr => hq r hr⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [upper (ε/2) (half_pos he),hE,hN] with q hq hE' hN'
    have hn : 0≤windowSup W E N q := Real.sSup_nonneg (by
      intro r hr; obtain ⟨t,ht,rfl⟩ := hr; exact div_nonneg (hE' t ht) (hN' t ht))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
    exact (Real.sSup_le hq (half_pos he).le).trans_lt (half_lt_self he)

theorem twilight_mem (B : Barrier) {P : ℝ→ℂ} (hP : B.GroundPole P) {J : ℝ→ℂ→ℂ}
    (h : Tendsto (fun q => B.twilight P J q/B.action q) atTop (𝓝 10)) :
    ∀ᶠ q in atTop, InWindow B P q (B.twilight P J q/Barrier.Gamma P q) := by
  filter_upwards [B.action_top.eventually_gt_atTop 0,width_pos_eventually B hP,
    h.eventually (lt_mem_nhds (by norm_num : (8:ℝ)<10)),h.eventually_lt_const (by norm_num : (10:ℝ)<12)]
    with q hs hg hl hu
  dsimp only [InWindow]
  rw [show Barrier.Gamma P q*(B.twilight P J q/Barrier.Gamma P q)=B.twilight P J q by field_simp]
  exact ⟨(lt_div_iff₀ hs).mp hl |>.le,(div_lt_iff₀ hs).mp hu |>.le⟩

end ABCFormal.MovingWindow
