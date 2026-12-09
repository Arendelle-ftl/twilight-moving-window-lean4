import ABCFormal.PoschlGroundSign
import ABCFormal.GlobalIVP
import ABCFormal.PoschlObservableResult

/-! Lowest long-lived outgoing mode of the translated Pöschl–Teller cavity.
For each sufficiently large fixed cavity parameter c, q tends to infinity.
The preparation can be chosen after selecting the pole. -/
noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set Complex Metric
open scoped Topology Interval

/-- For a nodeless limiting state every nonzero nonnegative source on
any fixed compact interval has a nonzero limiting pole overlap. -/
theorem nodeless_projection_bounds {c p₀ L : ℝ} (hc : 0<c) (hp₀ : 0<p₀) (hp₁ : p₀<1/2)
    {P : ℝ→ℂ} (hP : Tendsto P atTop (𝓝 (p₀:ℂ))) (hL : 0<L)
    (hsign : ∀ u v, ABCFormal.DirichletZeroSolution (fun x => liouvillePotential c x-p₀^2) u v →
      ∀ x, 0<x → 0<u x) {ψ : ℝ→ℝ} (hψ : Continuous ψ)
    (hn : ∀ x∈Icc 0 L, 0≤ψ x) (hw : ∃ x∈Ioo 0 L, 0<ψ x) :
    ∃ m M : ℝ, 0<m ∧ ∀ᶠ q : ℝ in atTop,
      m ≤ ‖poleInnerOverlap q c L ψ (P q)‖ ∧ ‖poleInnerOverlap q c L ψ (P q)‖ ≤ M := by
  obtain ⟨u,v,hiv⟩ := ABCFormal.exists_dirichletZeroSolution_of_continuous
    (show Continuous (fun x => liouvillePotential c x-p₀^2) by unfold liouvillePotential;fun_prop)
  let O := ∫ x : ℝ in (0)..L, u x*ψ x
  have hu := hsign u v hiv
  have hO : 0<O := by
    apply intervalIntegral.integral_pos hL ((hiv.u_cont.mono Icc_subset_Ici_self).mul hψ.continuousOn)
    · intro x hx
      exact mul_nonneg (hu x hx.1).le (hn x ⟨hx.1.le,hx.2⟩)
    · obtain ⟨x,hx,hpos⟩ := hw
      exact ⟨x,⟨hx.1.le,hx.2.le⟩,mul_pos (hu x hx.1) hpos⟩
  have hlim := (cavity_projection_liouville_limit hc hp₀ hp₁ hL.le hP hiv hψ).norm
  change Tendsto _ atTop (𝓝 ‖(O:ℂ)‖) at hlim
  rw [Complex.norm_of_nonneg hO.le] at hlim
  refine ⟨O/2,2*O,half_pos hO,?_⟩
  exact (hlim.eventually (le_mem_nhds (by linarith : O/2<O))).and
    (hlim.eventually (ge_mem_nhds (by linarith : O<2*O)))

/-- One lowest near-real simple pole works simultaneously for every fixed
compact positive source. The limiting Dirichlet wave has no nodes on the
open half-line; hence there is no restriction on the finite support size. -/
theorem lowest_inner_crest_twilight :
    ∃ P₀ : ℝ → ℝ, Tendsto (fun c => P₀ c*Real.log c) atTop (𝓝 Real.pi) ∧
      ∀ᶠ c : ℝ in atTop, 0<P₀ c ∧ P₀ c<1/2 ∧
        (∀ t : ℝ, 0≤t → t<P₀ c → ∃ δ : ℝ, 0<δ ∧ ∀ᶠ q : ℝ in atTop,
          ∀ z∈ball (t:ℂ) δ, rightJost (q^2) (Real.log (c*q)) z 0≠0) ∧
        ∃ r : ℝ, 0<r ∧ ∃ P : ℝ→ℂ, Tendsto P atTop (𝓝 (P₀ c:ℂ)) ∧
        (∀ᶠ q : ℝ in atTop, P q∈closedBall (P₀ c:ℂ) r ∧ (P q).re>0 ∧ (P q).im<0 ∧
          rightJost (q^2) (Real.log (c*q)) (P q) 0=0 ∧
          deriv (fun z => rightJost (q^2) (Real.log (c*q)) z 0) (P q)≠0 ∧
          ∀ z∈closedBall (P₀ c:ℂ) r, rightJost (q^2) (Real.log (c*q)) z 0=0 → z=P q) ∧
        let γ := fun q => -2*((P q)^2).im
        Tendsto (fun q : ℝ => Real.log (1/γ q)/(Real.pi*q)) atTop (𝓝 2) ∧
        ∀ L : ℝ, 0<L → ∀ ψ : ℝ→ℝ, Continuous ψ →
          (∀ x∈Icc 0 L, 0≤ψ x) → (∃ x∈Ioo 0 L, 0<ψ x) →
          Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (innerPoleWeight q c L ψ (P q))
            (innerCutConstant*‖preparedZeroDensity (q^2) (Real.log (c*q)) L ψ‖) (γ q))/(Real.pi*q))
              atTop (𝓝 10) ∧
          Tendsto (fun q : ℝ => Action.lateRoot (Action.balanceData (wellPoleWeight q c L ψ (P q))
            (crestCutNorm q (Real.log (c*q)) L ψ) (γ q))/(Real.pi*q)) atTop (𝓝 9) := by
  obtain ⟨P₀,hP₀,hs⟩ := exists_first_limiting_mode
  have hsign := first_mode_nodeless hP₀ (hs.mono fun c h => ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1⟩)
  refine ⟨P₀,hP₀,?_⟩
  filter_upwards [hs,hsign,eventually_gt_atTop (0:ℝ)] with c hh hsign hc
  obtain ⟨hp,hp',hrCut,h0,h1,h0',hunique⟩ := hh
  obtain ⟨r,hr,P,hP,hpole,hγ⟩ := poles_of_simple_limit hc hp hp' h0 h1
  refine ⟨hp,hp',?_,r,hr,P,hP,hpole,hγ,?_⟩
  · intro t ht htp
    rcases ht.eq_or_lt with heq|ht
    · subst t; simpa using jost_gap_zero hc h0'
    · have hpn : ‖(t:ℂ)‖<1/2 := by simpa [Real.norm_eq_abs,abs_of_pos ht] using htp.trans hp'
      exact jost_gap_of_limiting_ne hc hpn (fun heq => htp.ne (hunique t ht (htp.trans hrCut).le heq))
  · intro L hL ψ hψ hn hw
    exact physical_pole_envelopes_of_bounds hc hp hp' hP (hpole.mono (fun _ h => h.2.2.2.1))
      hL hψ hn hw (nodeless_projection_bounds hc hp hp' hP hL hsign hψ hn hw)

end ABCFormal.PoschlSeries
