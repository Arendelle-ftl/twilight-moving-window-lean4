import ABCFormal.ProfileCommon
import ABCFormal.ProfileTransferPartition

/-! The coefficient theorem for an ordinary finite partition, without a
preselected potential representative or any hypotheses on transfer matrices. -/
noncomputable section
namespace ABCFormal.ProfileModel
open ProfileTransfer Filter Set MeasureTheory
open scoped Topology Interval

private theorem finite_max_zero {V : ℝ→ℝ} (h : FiniteProfile V) :
    FiniteProfile (fun x => max (V x) 0) := by
  induction h with
  | smooth hc => exact .smooth (hc.max continuous_const)
  | @glue U V b hU hV ih =>
    convert FiniteProfile.glue b ih (hV.max (continuous_const (y:=(0:ℝ)))) using 1
    funext t
    by_cases hbt : b≤t <;> simp [hbt]

/-- Both initial preparations obey the coefficient 10 for a finite partition
specified by its usual local continuous extensions. The original potential
can have arbitrary point values at knots, and nonnegativity is only needed
almost everywhere. Both action denominators below use the original U. -/
theorem twilight_of_closed_cells (U : ℝ→ℝ) (N : ℕ) (x : ℕ→ℝ) (piece : ℕ→ℝ→ℝ)
    {a d vc : ℝ} (ha : 0<a) (hd : 0<d) (hvc : 0<vc) (start : x 0=0) (stop : x N=d)
    (step : ∀ j<N, x j<x (j+1))
    (cont : ∀ j<N, ContinuousOn (piece j) (Icc (x j) (x (j+1))))
    (same : ∀ j<N, EqOn U (piece j) (Ioo (x j) (x (j+1))))
    (nonneg : ∀ᵐ t ∂volume.restrict (Icc 0 d), 0≤U t)
    (mass : ∀ s t : ℝ, 0≤s → s<t → t≤d → 0<∫ y in s..t, U y) :
    ∃ B : Barrier, B.a=a ∧ B.d=d ∧ U =ᵐ[volume.restrict (Icc 0 d)] B.U ∧
      ∃ P : ℝ→ℂ, ∃ k : ℝ→ℝ, B.GroundPole P ∧ B.CappedGround vc k ∧
      ∀ J ∈ ({B.boxedSource,B.groundSource vc k}:Set (ℝ→ℂ→ℂ)),
        Tendsto (fun q => B.twilight P J q/(q*(∫ y in (0:ℝ)..d, Real.sqrt (U y)))) atTop (𝓝 10) ∧
        Tendsto (fun q => B.twilight P J q/(∫ y in (0:ℝ)..d, Real.sqrt (q^2*U y-((P q)^2).re)))
          atTop (𝓝 10) := by
  obtain ⟨W,hW,_,_,hr⟩ := representative_of_piecewise_continuous U N x piece step cont same
  rw [start,stop] at hr
  let V := fun t => max (W t) 0
  have hV : FiniteProfile V := finite_max_zero hW
  have he : U =ᵐ[volume.restrict (Icc 0 d)] V := by
    filter_upwards [hr,nonneg] with t ht hn
    simp [V,← ht,hn]
  have eq_int (g : ℝ→ℝ) {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤d) :
      (∫ y in s..t, g (V y)) = ∫ y in s..t, g (U y) := by
    rw [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hst]
    apply integral_congr_ae
    have hi : Ioc s t ⊆ Icc 0 d := Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht)
    have he' : U =ᵐ[volume.restrict (Ioc s t)] V := ae_mono (Measure.restrict_mono_set volume hi) he
    exact he'.mono fun _ h => congrArg g h.symm
  have hM : ∀ s t : ℝ, 0≤s → s<t → t≤d → 0<∫ y in s..t, V y := by
    exact fun s t hs hst ht => (eq_int id hs hst.le ht).symm ▸ mass s t hs hst ht
  let B := Barrier.ofProfile a d V ha hd hV (fun t _ => le_max_right ..) hM
  obtain ⟨P,k,hP,hk,_,H,_⟩ := B.common_twilight vc hvc
  refine ⟨B,rfl,rfl,he,P,k,hP,hk,?_⟩
  intro J hJ
  have hc := H J hJ
  have hA := eq_int Real.sqrt le_rfl hd.le le_rfl
  have hR (q : ℝ) := eq_int (fun v => Real.sqrt (q^2*v-((P q)^2).re)) le_rfl hd.le le_rfl
  constructor
  · exact hc.2.1.congr fun q => by change _/(q*∫ y in (0:ℝ)..d, Real.sqrt (V y))=_; rw [hA]
  · exact hc.2.2.1.congr fun q => by change _/(∫ y in (0:ℝ)..d, Real.sqrt (q^2*V y-((P q)^2).re))=_; rw [hR q]

end ABCFormal.ProfileModel
