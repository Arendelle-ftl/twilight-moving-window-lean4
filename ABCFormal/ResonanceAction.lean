import ABCFormal.OffsetResult
import ABCFormal.PoschlPhysical

/-! Conversion of each solvable model's height parameter to the forbidden
action at the real part of the actual pole energy. -/
noncomputable section
namespace ABCFormal
open Filter Real Set
open scoped Topology Interval

private theorem renormalize {X T S : ℝ→ℝ} {A : ℝ}
    (hx : Tendsto (fun q => X q/T q) atTop (𝓝 A))
    (hs : Tendsto (fun q => S q/T q) atTop (𝓝 1))
    (hT : ∀ᶠ q in atTop, T q≠0) :
    Tendsto (fun q => X q/S q) atTop (𝓝 A) := by
  have h := hx.div hs one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hT] with q hq
  exact div_div_div_cancel_right₀ hq _ _

/-- For model B, b² is measured from the true continuum floor; (Re k²+s²)
is the resonance energy measured from that same floor. -/
theorem square_resonance_action_scale {p₀ s L A : ℝ} {k : ℝ→ℂ} {X : ℝ→ℝ}
    (hL : 0<L) (hk : Tendsto k atTop (𝓝 (p₀:ℂ)))
    (hX : Tendsto (fun b => X b/(b*L)) atTop (𝓝 A)) :
    Tendsto (fun b => X b/(sqrt (b^2-((k b)^2).re-s^2)*L)) atTop (𝓝 A) := by
  let E := fun b => ((k b)^2).re+s^2
  have hE : Tendsto E atTop (𝓝 (((p₀:ℂ)^2).re+s^2)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (hk.pow 2)).add_const _
  have hp := Square.high_momentum_ratio (fun b => -(E b)) (hE.neg.div_atTop
    (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0)))
  apply renormalize hX _ ((eventually_gt_atTop (0:ℝ)).mono fun b hb => mul_ne_zero hb.ne' hL.ne')
  apply hp.congr'
  filter_upwards with b
  rw [mul_div_mul_right _ _ hL.ne']
  congr 2
  dsimp [E]
  ring

namespace PoschlTeller
/-- Full forbidden action between the two turning points at Re(p²). -/
def resonanceAction (q B : ℝ) (p : ℂ) : ℝ :=
  let r := turningRadius q (sqrt ((p^2).re))
  ∫ x in (B-r)..(B+r), sqrt (potential q B x - (p^2).re)

theorem poschl_resonance_action_scale {p₀ A : ℝ} {p : ℝ→ℂ} {X B : ℝ→ℝ}
    (hp₀ : 0<p₀) (hp : Tendsto p atTop (𝓝 (p₀:ℂ)))
    (hX : Tendsto (fun q => X q/(π*q)) atTop (𝓝 A)) :
    Tendsto (fun q => X q/resonanceAction q (B q) (p q)) atTop (𝓝 A) := by
  let E := fun q => ((p q)^2).re
  let k := fun q => sqrt (E q)
  have hE : Tendsto E atTop (𝓝 (p₀^2)) := by
    simpa [Function.comp_def,E,←Complex.ofReal_pow] using Complex.continuous_re.continuousAt.tendsto.comp (hp.pow 2)
  have hk : Tendsto k atTop (𝓝 p₀) := by
    simpa [Function.comp_def,k,Real.sqrt_sq hp₀.le] using Real.continuous_sqrt.continuousAt.tendsto.comp hE
  have hratio := tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop) |>.sub (hk.div_atTop tendsto_id)
  rw [sub_zero] at hratio
  apply renormalize hX _ ((eventually_gt_atTop (0:ℝ)).mono fun q hq => mul_ne_zero pi_ne_zero hq.ne')
  apply hratio.congr'
  filter_upwards [hk.eventually (Ioi_mem_nhds hp₀),hk.eventually_lt_const (show p₀<p₀+1 by linarith),
    eventually_gt_atTop (p₀+1)] with q hpos hsmall hq
  have hqp : 0<q := hpos.trans (hsmall.trans hq)
  have he : 0≤E q := (Real.sqrt_pos.mp hpos).le
  have ha := action_exact (B q) hpos (hsmall.trans hq)
  have hr : resonanceAction q (B q) (p q) = π*(q-k q) := by
    change (∫ x in (B q-turningRadius q (k q))..(B q+turningRadius q (k q)),
      sqrt (potential q (B q) x - E q)) = _
    have heq : k q^2=E q := Real.sq_sqrt he
    simpa only [heq] using ha
  change 1-k q/q=resonanceAction q (B q) (p q)/(π*q)
  rw [hr]; field_simp [pi_ne_zero,hqp.ne']
end PoschlTeller

namespace PoschlSeries
open PoschlTeller
/-- Both late crossovers in units of the forbidden action at the actual
resonance energy. The positive capped state and outgoing pole are selected
from the translated potential. -/
theorem capped_crossings_per_resonance_action :
    ∀ᶠ c : ℝ in atTop, ∃ p : ℝ→ℂ, ∃ eig : ℝ→ℝ, ∃ ψ dψ : ℝ→ℝ→ℝ,
      let B := fun q : ℝ => log (c*q)
      let S := fun q : ℝ => resonanceAction q (B q) (p q)
      let X := fun q R => cappedScaledTwilight q c R (p q) (ψ q)
      (∀ᶠ q : ℝ in atTop, rightJost (q^2) (B q) (p q) 0=0 ∧
        CappedPreparation q (B q) (eig q) (ABCFormal.CapShooting.energyUpper c) (ψ q) (dψ q)) ∧
      Tendsto (fun q => log (1/(-2*((p q)^2).im))/S q) atTop (𝓝 2) ∧
      Tendsto (fun q => X q (allowedEdge q (B q) (eig q))/S q) atTop (𝓝 10) ∧
      Tendsto (fun q => X q (B q)/S q) atTop (𝓝 9) := by
  obtain ⟨p₀,_,hh⟩ := physical_capped_twilight
  filter_upwards [hh] with c hc
  obtain ⟨hp₀,_,_,p,eig,ψ,dψ,hp,hprops,hwidth,ha,hc⟩ := hc
  exact ⟨p,eig,ψ,dψ,hprops.mono (fun _ h => ⟨h.2.2.1,h.2.2.2.2.1⟩),
    poschl_resonance_action_scale hp₀ hp hwidth,
    poschl_resonance_action_scale hp₀ hp ha,poschl_resonance_action_scale hp₀ hp hc⟩
end PoschlSeries

/-- Appendix B in resonance-action units, at resonance energy Re(k²). -/
theorem boxed_crossing_per_resonance_action {s L : ℝ} (hs : 0≤s) (hL : 0<L) :
    ∃ k : ℝ→ℂ, Tendsto k atTop (𝓝 (π:ℂ)) ∧
      (∀ᶠ b : ℝ in atTop, OffsetPole.denominator (k b) (OffsetBranch.exterior s (k b))
        (Twilight.rightBarrierRoot b (OffsetBranch.exterior s (k b))) L=0) ∧
      Tendsto (fun b => OffsetResult.lifetimeCount s L b (k b)/(sqrt (b^2-((k b)^2).re-s^2)*L))
        atTop (𝓝 10) := by
  obtain ⟨k,hk,hzero,_,_,_,_,hx⟩ := OffsetResult.fixed_width_ground_envelope hs hL
  exact ⟨k,hk,hzero,square_resonance_action_scale hL hk hx⟩
end ABCFormal
