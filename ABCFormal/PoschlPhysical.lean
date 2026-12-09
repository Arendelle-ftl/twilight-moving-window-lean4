import ABCFormal.PoschlCappedResidueResult
import ABCFormal.CapPoleTightTail
import ABCFormal.PoschlCappedExistence
import ABCFormal.PoschlGroundSign

/-! Physical Pöschl–Teller twilight envelopes with the normalized capped
ground preparation, the lowest near-real outgoing pole, and both observation
windows. All residue and threshold weights are the explicit state projections. -/
noncomputable section
open Real Filter Set MeasureTheory Metric
open scoped Topology
namespace ABCFormal.PoschlSeries
open ABCFormal.PoschlTeller

/-- Exact scaled late crossing using the magnitudes of the pole and threshold
vectors on [0,R]. The selected pole width is −2 Im(p²). -/
def cappedScaledTwilight (q c R : ℝ) (p : ℂ) (ψ : ℝ → ℝ) : ℝ :=
  Action.lateRoot (Action.balanceData (cappedPoleNorm q c R p ψ)
    (cappedCutNorm q (log (c*q)) R ψ) (-2*(p^2).im))

theorem capped_first_mode_coupling {c E p₀ : ℝ} {eig : ℝ → ℝ} {p : ℝ → ℂ} {ψ dψ : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hE : 0 ≤ E) (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hprep : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q))
    (hground : ∀ u v, ABCFormal.DirichletZeroSolution (fun x => liouvillePotential c x - p₀^2) u v →
      ∀ x, 0 < x → 0 < u x) :
    ∃ m M : ℝ, 0 < m ∧ ∀ᶠ q in atTop,
      m ≤ ‖fullPoleCoupling q c (p q) (ψ q)‖ ∧ ‖fullPoleCoupling q c (p q) (ψ q)‖ ≤ M := by
  have hV : Continuous (fun x => liouvillePotential c x - p₀^2) := by unfold liouvillePotential; fun_prop
  obtain ⟨u,v,hu⟩ := ABCFormal.exists_dirichletZeroSolution_of_continuous hV
  have hn : ‖(p₀:ℂ)‖ < 1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀]
  exact full_coupling_bounds hc hE hp₀ hp₁ hlim hu (hground _ _ hu) hprep (by
    intro ε hε R
    obtain ⟨L,hL,_,ht⟩ := capped_full_pole_tight hc hE ε hε R
    refine ⟨L,hL,?_⟩
    filter_upwards [hprep,ht,hlim.norm.eventually (gt_mem_nhds hn),hlim.eventually_ne
      (Complex.ofReal_ne_zero.mpr hp₀.ne')] with q hq hT hp hn
    exact hT _ _ _ _ hq hp.le hn)

theorem capped_first_mode_envelopes {c E p₀ : ℝ} {eig : ℝ → ℝ} {p : ℝ → ℂ} {ψ dψ : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hE : 0 ≤ E) (hp₀ : 0 < p₀) (hp₁ : p₀ < 1/2) (hlim : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hzero : ∀ᶠ q in atTop, rightJost (q^2) (log (c*q)) (p q) 0 = 0)
    (hprep : ∀ᶠ q in atTop, CappedPreparation q (log (c*q)) (eig q) E (ψ q) (dψ q))
    (hground : ∀ u v, ABCFormal.DirichletZeroSolution (fun x => liouvillePotential c x - p₀^2) u v →
      ∀ x, 0 < x → 0 < u x) :
    Tendsto (fun q : ℝ => cappedScaledTwilight q c (allowedEdge q (log (c*q)) (eig q)) (p q) (ψ q)/(π*q))
      atTop (𝓝 10) ∧
    Tendsto (fun q : ℝ => cappedScaledTwilight q c (log (c*q)) (p q) (ψ q)/(π*q)) atTop (𝓝 9) := by
  obtain ⟨m,M,hm,hs⟩ := capped_first_mode_coupling hc hE hp₀ hp₁ hlim hprep hground
  exact capped_pole_twilight_of_coupling hc hE hp₀ hp₁ hlim hzero hprep hm hs

/-- For sufficiently large, fixed c the first positive near-real resonance
and a normalized capped ground preparation exist. Taking q→∞ at this fixed
c gives ten actions on the allowed interval and nine actions up to the crest.
The cap source is integrated over the full half-line. -/
theorem physical_capped_twilight :
    ∃ p₀ : ℝ → ℝ, Tendsto (fun c => p₀ c*log c) atTop (𝓝 π) ∧
      ∀ᶠ c : ℝ in atTop, 0 < p₀ c ∧ p₀ c < 1/2 ∧
        (∀ t : ℝ, 0 ≤ t → t < p₀ c → ∃ δ : ℝ, 0<δ ∧ ∀ᶠ q : ℝ in atTop,
          ∀ z ∈ ball (t:ℂ) δ, rightJost (q^2) (log (c*q)) z 0 ≠ 0) ∧
        ∃ p : ℝ → ℂ, ∃ eig : ℝ → ℝ, ∃ ψ dψ : ℝ → ℝ → ℝ,
          Tendsto p atTop (𝓝 (p₀ c:ℂ)) ∧
          (∀ᶠ q : ℝ in atTop, (p q).re > 0 ∧ (p q).im < 0 ∧
            rightJost (q^2) (log (c*q)) (p q) 0 = 0 ∧
            deriv (wallValue q c) (p q) ≠ 0 ∧
            CappedPreparation q (log (c*q)) (eig q) (ABCFormal.CapShooting.energyUpper c) (ψ q) (dψ q) ∧
            (∫ x in Ioi (0:ℝ), (dψ q x)^2)+(∫ x in Ioi (0:ℝ), cappedPotential q (log (c*q)) x*(ψ q x)^2)=eig q) ∧
          Tendsto (fun q => log (1/(-2*((p q)^2).im))/(π*q)) atTop (𝓝 2) ∧
          Tendsto (fun q => cappedScaledTwilight q c (allowedEdge q (log (c*q)) (eig q)) (p q) (ψ q)/(π*q)) atTop (𝓝 10) ∧
          Tendsto (fun q => cappedScaledTwilight q c (log (c*q)) (p q) (ψ q)/(π*q)) atTop (𝓝 9) := by
  obtain ⟨p₀,hp,h⟩ := exists_first_limiting_mode
  have hr : ∀ᶠ c : ℝ in atTop, 0<p₀ c ∧ p₀ c<1/2 ∧ limitingWall c (p₀ c)=0 ∧ deriv (limitingWall c) (p₀ c:ℂ)≠0 := h.mono fun c hc => ⟨hc.1,hc.2.1,hc.2.2.2.1,hc.2.2.2.2.1⟩
  have hsign := first_mode_nodeless hp hr
  refine ⟨p₀,hp,?_⟩
  filter_upwards [h,hsign,eventually_gt_atTop (0:ℝ)] with c hq hpos hc
  obtain ⟨hp0,hp1,hsmall,hwall,hder,hder0,hfirst⟩ := hq
  obtain ⟨r,_,p,hp₀,hbranch,hwidth⟩ := poles_of_simple_limit hc hp0 hp1 hwall hder
  obtain ⟨eig,ψ,dψ,hprep⟩ := exists_capped_preparation hc
  have hgap (t : ℝ) (ht : 0 ≤ t) (htp : t < p₀ c) : ∃ δ : ℝ, 0<δ ∧ ∀ᶠ q : ℝ in atTop, ∀ z∈ball (t:ℂ) δ, rightJost (q^2) (log (c*q)) z 0≠0 := by
    rcases ht.eq_or_lt with h|ht
    · subst t; exact jost_gap_zero hc hder0
    · have htn : ‖(t:ℂ)‖<1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using htp.trans hp1
      exact jost_gap_of_limiting_ne hc htn (fun ht₀ => htp.ne <| hfirst t ht (htp.trans hsmall).le ht₀)
  refine ⟨hp0,hp1,hgap,p,eig,ψ,dψ,hp₀,?_,hwidth,?_⟩
  · filter_upwards [hbranch,hprep] with q ⟨_,hr,hi,hz,hd,_⟩ hpr
    exact ⟨hr,hi,hz,hd,hpr⟩
  · exact capped_first_mode_envelopes hc (by unfold ABCFormal.CapShooting.energyUpper; positivity)
      hp0 hp1 hp₀ (hbranch.mono fun q hq => hq.2.2.2.1) (hprep.mono fun q hq => hq.1) hpos

end ABCFormal.PoschlSeries
