import ABCFormal.PaperOffsetCapTestLimit
import ABCFormal.PaperOffsetCapPhysical
import ABCFormal.PaperPointObservation
import ABCFormal.PaperOffsetPointDensity

/-! The continuous well representative for the actual capped evolution,
including its unwindowed pointwise threshold coefficient. -/
noncomputable section
namespace ABCFormal.PaperOffset.CapSolve
open Set Filter MeasureTheory Complex Twilight MovingEvolution CapWave PaperEnergyTranslation
open scoped Topology ENNReal

theorem capped_well_representative {s b L a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (ha : 0<a) (hh : 0<h) (hN : 0<Real.sqrt (capNormSq a h))
    (disp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a) (t : ℝ) :
    let f := vector L a h hL.le hh
    let U := fun x => fullFourier (fun z => energySqrt z*capPointFactor s b L x a h z) t
    ((halfLineUnitaryEvolution (family s b L) 0 t f : ℝ → ℂ) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] U) ∧
      ContinuousOn U (Icc (0:ℝ) 1) := by
  apply unitary_well_representative (family s b L) 0 _ (fun x => capPointFactor s b L x a h)
    (cap_density_joint hs hb hL hh hN) (cap_density_high hh hN disp hm)
  intro S hS sub t
  apply positive_stone_fourier _ _ (family_nonnegative s b L) _ _
    (fun _ he => cap_test_continuous hs hb hL hh hN sub he)
    (cap_test_high hh hN disp hm hS sub)
    (fun _ he => tested_boundary hs hb hL ha hh disp hm hS sub he)

def physicalWell (s b L a h t x : ℝ) : ℂ :=
  exp (I*(s:ℂ)^2*t)*fullFourier (fun z => energySqrt z*capPointFactor s b L x a h z) t

/-- The original-energy evolution has this explicit continuous well
representative at every time. -/
theorem physical_well_representative {s b L q a h : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L)
    (ha : 0<a) (hh : 0<h) (hN : 0<Real.sqrt (capNormSq a h))
    (hβ : b^2=q^2+s^2) (disp : b^2-h^2=a^2+s^2) (hm : a*Real.cos a = -h*Real.sin a) (t : ℝ) :
    let f := vector L a h hL.le hh
    let H := DirichletFamily.fixed (physicalPotential s q L) (physical_bounded s q L)
    ((halfLineUnitaryEvolution H 0 t f : ℝ → ℂ) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] physicalWell s b L a h t) ∧
      ContinuousOn (physicalWell s b L a h t) (Icc (0:ℝ) 1) := by
  have fam := family_eq_shifted (s:=s) hL.le hβ
  let f := vector L a h hL.le hh
  let v := halfLineUnitaryEvolution (family s b L) 0 t f
  let c := exp (I*(s:ℂ)^2*t)
  obtain ⟨he,hc⟩ := capped_well_representative hs hb hL ha hh hN disp hm t
  refine ⟨?_,continuousOn_const.mul hc⟩
  rw [offset_unitary,←fam,←well_restrict (1:ℝ)] 
  rw [←well_restrict (1:ℝ)] at he
  filter_upwards [ae_restrict_of_ae (s:=Ioc (0:ℝ) 1) (Lp.coeFn_smul c v),he] with x hx hv
  change (c • v) x = _
  rw [hx,Pi.smul_apply,smul_eq_mul]
  exact congrArg (c*·) hv

/-- At each interior point the continuous representative of the actual
unitary evolution of the normalized ground state has a nonzero t⁻³ᐟ²
threshold coefficient, after removing its floor phase. -/
theorem physical_capped_point_endpoint {s L x : ℝ} (hs : 0≤s) (hL : 0<L) (hx : x∈Ioo (0:ℝ) 1) :
    ∀ᶠ b : ℝ in atTop, ∃ hh : 0<capK s b,
      let q := capHeight s b
      let a := capA s b
      let h := capK s b
      let f := vector L a h hL.le hh
      let H := DirichletFamily.fixed (physicalPotential s q L) (physical_bounded s q L)
      let C := fourierLead (capPointFactor s b L x a h 0)
      ‖f‖=1 ∧ (f,((a^2:ℝ):ℂ) • f)∈(plateauHamiltonian q).graph ∧
      (∀ t, ((halfLineUnitaryEvolution H 0 t f : ℝ→ℂ) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
          physicalWell s b L a h t) ∧ ContinuousOn (physicalWell s b L a h t) (Icc (0:ℝ) 1)) ∧
      C≠0 ∧ Tendsto (fun t : ℝ => t^(3/2:ℝ) • (exp (-I*(s:ℂ)^2*t)*physicalWell s b L a h t x)) atTop (𝓝 C) := by
  have hn := (capNormSq_limit s).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have ha := (cap_parameters_limit s).1.eventually (lt_mem_nhds Real.pi_pos)
  filter_upwards [hn,ha,cap_parameters_equations s,eventually_gt_atTop s,
    (OffsetBranch.physical_height_tendsto s).eventually_gt_atTop Real.pi,
    capped_first_full_endpoints hs hL hx.1] with b npos apos eqs hb hq endpoint
  have hβ := capHeight_sq_add hs hb.le
  obtain ⟨norm,ground⟩ := vector_ground hL.le hq eqs.1
  refine ⟨eqs.1,norm,ground,fun t =>
    physical_well_representative hs (hs.trans_lt hb) hL apos eqs.1 (Real.sqrt_pos.mpr npos)
      hβ eqs.2.1 eqs.2.2 t,endpoint.1.1,endpoint.1.2.congr fun t => ?_⟩
  rw [physicalWell,←mul_assoc,←Complex.exp_add]
  rw [show -I*(s:ℂ)^2*t+I*s^2*t=0 by ring,Complex.exp_zero,one_mul]

end ABCFormal.PaperOffset.CapSolve
