import ABCFormal
import Lean.Util.CollectAxioms

/-! Traverse the imported proof dependencies of the new public and private
constants. Reject unexpected axioms, including sorryAx. Source matches
use declaration names and the compiler's private module prefix. -/
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut checked : Array Name := #[]
  let mut runtime : Array Name := #[]
  for (n, _) in env.constants do
    let s := n.toString
    if s.startsWith "ABCFormal." || s.startsWith "_private.ABCFormal." then
      let some ci := env.checked.get.find? n | throwError "Missing {n}"
      if ci.isUnsafe || ci.isPartial then
        runtime := runtime.push n
      else
        checked := checked.push n
  if checked.size == 0 then throwError "No ABC declarations were imported"
  let mut axioms : NameSet := {}
  for n in checked do
    for ax in ← collectAxioms n do
      axioms := axioms.insert ax
  let axiomNames := axioms.toArray.qsort Name.lt
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let unexpected := axiomNames.filter fun n => !allowed.contains n
  unless unexpected.isEmpty do throwError "Unexpected axioms {unexpected.toList}"
  logInfo m!"Transitive audit: {checked.size} safe ABC constants, {runtime.size} excluded compiler/runtime declarations. Axioms: {axiomNames.toList}"

#print axioms ABCFormal.Criteria.whole_ray_twilight
#print axioms ABCFormal.Action.observed_crossing_scale
#print axioms ABCFormal.Compact.compact_prepared_endpoint
#print axioms ABCFormal.Square.full_ground_survival_endpoint
#print axioms ABCFormal.OffsetResult.fixed_width_ground_envelope
#print axioms ABCFormal.CapWave.capped_point_envelope_ten
#print axioms ABCFormal.PoschlSeries.physical_lowest_near_real_width
#print axioms ABCFormal.PoschlSeries.lowest_inner_crest_twilight
#print axioms ABCFormal.PoschlSeries.capped_full_pole_tight
#print axioms ABCFormal.PoschlSeries.physical_capped_twilight
#print axioms ABCFormal.StandingWave.wall_diagonal_mismatch
#print axioms ABCFormal.PoschlSeries.CappedPreparation.rayleigh_core
#print axioms ABCFormal.PoschlTeller.poschl_resonance_action_scale
#print axioms ABCFormal.square_resonance_action_scale
#print axioms ABCFormal.PoschlSeries.capped_fourier_endpoint
#print axioms ABCFormal.PoschlSeries.capped_first_mode_survival
#print axioms ABCFormal.PoschlSeries.fullCapFourier
#print axioms ABCFormal.PoschlSeries.physical_capped_observables
#print axioms ABCFormal.PoschlSeries.survival_resolvent_residue
#print axioms ABCFormal.PoschlSeries.capped_crossings_per_resonance_action
#print axioms ABCFormal.boxed_crossing_per_resonance_action
#print axioms ABCFormal.CapWave.capped_first_window_endpoint
#print axioms ABCFormal.Compact.compact_full_prepared_endpoint
#print axioms ABCFormal.CapWave.capped_first_full_endpoints
#print axioms ABCFormal.PoschlSeries.ground_twilight_actions
#print axioms ABCFormal.CapWave.capped_scalar_envelope_ten
#print axioms ABCFormal.PoschlSeries.capped_detector_fourier_endpoint
#print axioms ABCFormal.CapWave.physical_capped_scalar_twilight
#print axioms ABCFormal.CapWave.capped_survival_resonance_action
#print axioms ABCFormal.CapWave.cap_double_green_density

#print axioms ABCFormal.ProfileResonanceAction.interval_resonance_action
#print axioms ABCFormal.ProfileTerminal.slope_profile_action
#print axioms ABCFormal.ProfileTerminal.terminal_inverse_impedance
#print axioms ABCFormal.ProfilePropagation.actual_asymptotic
#print axioms ABCFormal.ProfileModel.Barrier.boxed_twilight
#print axioms ABCFormal.ProfileCap.finite_profile_rayleigh_core
#print axioms ABCFormal.ProfileCapMass.uniform_barrier
#print axioms ABCFormal.ProfileModel.Barrier.capMass_limit
#print axioms ABCFormal.ProfileModel.Barrier.common_twilight
#print axioms ABCFormal.ProfileUniversality.action_matching_iff
#print axioms ABCFormal.ProfileModel.Barrier.physical_cap_mass_limit
#print axioms ABCFormal.ProfilePoleCap.BarrierWave.physical_expectation
#print axioms ABCFormal.ProfileModel.twilight_of_closed_cells
#print axioms ABCFormal.ProfileModel.Barrier.capped_whole_threshold
#print axioms ABCFormal.ProfileModel.Barrier.boxed_whole_threshold
#print axioms ABCFormal.ProfileModel.Barrier.capped_prefactors
#print axioms ABCFormal.ProfileWellSource.well_supported_twilight
#print axioms ABCFormal.ProfileModel.Barrier.matched_prefactors
#print axioms ABCFormal.ProfileModel.Barrier.tail_width_constant_formula
#print axioms ABCFormal.ProfileModel.Barrier.capGreenEvolution_threshold
#print axioms ABCFormal.ProfileSoftEdge.twilight_per_height_parameter
#print axioms ABCFormal.ProfileWellSource.green_residue
#print axioms ABCFormal.ProfileModel.Barrier.boxedGreenEvolution_strong
#print axioms ABCFormal.ProfileModel.Barrier.capped_ground_strong

#print axioms ABCFormal.FermiGas.filled_isOccupation
#print axioms ABCFormal.FermiGas.fermiDirac_isOccupation
#print axioms ABCFormal.FermiGas.uniform_orbital_window
#print axioms ABCFormal.FermiGas.weighted_window_limit
#print axioms ABCFormal.FermiGas.weighted_window_wave
#print axioms ABCFormal.FermiGas.weighted_window_number_estimate
#print axioms ABCFormal.FermiGas.weighted_window_number
#print axioms ABCFormal.FermiGas.weighted_fixed_height
#print axioms ABCFormal.FermiGas.weighted_twilight
