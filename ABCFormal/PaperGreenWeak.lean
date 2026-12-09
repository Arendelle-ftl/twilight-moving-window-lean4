import ABCFormal.PaperGreenCap
import ABCFormal.PaperGreenPrimitive

/-! Weak Green identity for a measurable Schrödinger potential. The
quasiderivative equation involves only the continuous primitive Q; the
weak derivative Q'=V is used through the proved triangular Fubini formula. -/
noncomputable section
namespace ABCFormal.PaperGreen
open Complex MeasureTheory Set Filter Twilight
open scoped Topology Interval ENNReal ContDiff ComplexConjugate

theorem truncate_integral {g : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x, R ≤ x → g x=0) :
    (∫ x in Ioi (0:ℝ), g x) = ∫ x in (0:ℝ)..R, g x := by
  rw [intervalIntegral.integral_of_le hR, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : 0 < x
  · by_cases hxr : x ≤ R
    · simp [hx,hxr]
    · simp [hx,hxr,hs x (lt_of_not_ge hxr).le]
  · simp [hx]

theorem quasi_forced_graph {V Q : ℝ → ℝ} (hv : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    (hlocal : LocallyIntegrable V volume) (cQ : Continuous Q)
    (hQ : ∀ x, (Q x:ℂ) = ∫ t in (0:ℝ)..x, (V t:ℂ))
    {z : ℂ} {f y r : ℝ → ℂ} (hf : Continuous f) (hy : MemLp y 2 halfLineMeasure)
    (hf2 : MemLp f 2 halfLineMeasure) (h0 : y 0=0)
    (dy : ∀ x, HasDerivAt y ((Q x:ℂ)*y x+r x) x)
    (dr : ∀ x, HasDerivAt r (-((Q x:ℂ)^2+z)*y x-(Q x:ℂ)*r x-f x) x) :
    (hy.toLp y,z • hy.toLp y+hf2.toLp f) ∈ (hamiltonian V hv).graph := by
  apply graph_from_green_identity hv hy hf2
  intro g hg hc hg0 _
  obtain ⟨R0,hp,hgR⟩ := compactSource_exists_positive_cutoff hc
  obtain ⟨R1,_,hdR⟩ := compactSource_exists_positive_cutoff hc.deriv
  obtain ⟨R2,_,hddR⟩ := compactSource_exists_positive_cutoff hc.deriv.deriv
  let R := max R0 (max R1 R2)
  have hR0 : R0≤R := le_max_left .. 
  have hR1 : R1≤R := (le_max_left ..).trans (le_max_right ..)
  have hR2 : R2≤R := (le_max_right ..).trans (le_max_right ..)
  have hR := hp.le.trans hR0
  let D := fun x => star (y x)*deriv (deriv g) x-star (((V x:ℂ)-z)*y x-f x)*g x
  change (∫ x in Ioi (0:ℝ), D x)=0
  rw [truncate_integral hR (fun x hx => by simp [D,hgR _ (hR0.trans hx),hddR _ (hR2.trans hx)])]
  let Y := fun x => (Q x:ℂ)*y x+r x
  let W := fun x => -((Q x:ℂ)^2+z)*y x-(Q x:ℂ)*r x-f x
  let P := fun x => conj (y x)*g x
  let P' := fun x => conj (Y x)*g x+conj (y x)*deriv g x
  let B := fun x => conj (y x)*deriv g x-conj (r x)*g x
  let B' := fun x => (conj (Y x)*deriv g x+conj (y x)*deriv (deriv g) x) -
    (conj (W x)*g x+conj (r x)*deriv g x)
  have cg' := (contDiff_infty_iff_deriv.mp hg).2
  have dg (x : ℝ) := (hg.differentiable (by simp) x).hasDerivAt
  have dgd (x : ℝ) := (cg'.differentiable (by simp) x).hasDerivAt
  have dcy (x : ℝ) := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (dy x)
  have dcr (x : ℝ) := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (dr x)
  have dP (x : ℝ) : HasDerivAt P (P' x) x := (dcy x).mul (dg x)
  have dB (x : ℝ) : HasDerivAt B (B' x) x := ((dcy x).mul (dgd x)).sub ((dcr x).mul (dg x))
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun x => (dy x).continuousAt
  have cr : Continuous r := continuous_iff_continuousAt.mpr fun x => (dr x).continuousAt
  have cQc := Complex.continuous_ofReal.comp cQ
  have cY : Continuous Y := (cQc.mul cy).add cr
  have cW : Continuous W := (((cQc.pow 2).add continuous_const).neg.mul cy).sub (cQc.mul cr) |>.sub hf
  have cP' : Continuous P' := ((continuous_conj.comp cY).mul hg.continuous).add
    ((continuous_conj.comp cy).mul cg'.continuous)
  have cB' : Continuous B' := (((continuous_conj.comp cY).mul cg'.continuous).add
    ((continuous_conj.comp cy).mul ((contDiff_infty_iff_deriv.mp cg').2.continuous))).sub
    (((continuous_conj.comp cW).mul hg.continuous).add ((continuous_conj.comp cr).mul cg'.continuous))
  have hIB : (∫ x in (0:ℝ)..R, B' x)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dB x) (cB'.intervalIntegrable ..)]
    simp [B,hgR _ hR0,hdR _ hR1,hg0,h0]
  have hvc : IntegrableOn (fun x => (V x:ℂ)) (Icc 0 R) := (hlocal.integrableOn_isCompact isCompact_Icc).ofReal
  have hvP := hvc.mul_continuousOn ((continuous_const (y:=P R)).sub
    ((continuous_conj.comp cy).mul hg.continuous)).continuousOn isCompact_Icc
  have hIv : IntervalIntegrable (fun x => (V x:ℂ)*(P R-P x)) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (hvP.mono_set Ioc_subset_Icc_self)
  have hIQ : IntervalIntegrable (fun x => (Q x:ℂ)*P' x) volume 0 R :=
    (cQc.mul cP').intervalIntegrable (μ:=volume) 0 R
  have hparts := primitive_ibp hR (hvc.mono_set Ioc_subset_Icc_self) dP cP'
  simp_rw [← hQ] at hparts
  have hpoint (x : ℝ) : D x = B' x + (V x:ℂ)*(P R-P x) - (Q x:ℂ)*P' x := by
    simp only [D,B',P,P',Y,W,hgR _ hR0,mul_zero,zero_sub,map_add,map_sub,map_mul,map_pow,
      map_neg,Complex.star_def,conj_ofReal]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub ((cB'.intervalIntegrable ..).add hIv) hIQ,
    intervalIntegral.integral_add (cB'.intervalIntegrable ..) hIv,hIB,zero_add,hparts,sub_self]

end ABCFormal.PaperGreen
