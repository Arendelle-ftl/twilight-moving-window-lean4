import ABCFormal
import Lean.Util.CollectAxioms

/-! Cross-check every moving-window source module against the actually imported
environment, then collect axioms by module of origin. This includes private
declarations and declarations made outside the default module namespace. -/
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut modules : Array ModuleIdx := #[]
  for entry in ← ("ABCFormal" : System.FilePath).readDir do
    if entry.fileName.startsWith "Moving" && entry.fileName.endsWith ".lean" then
      let modName := Name.str `ABCFormal (entry.fileName.dropEnd 5).copy
      let some idx := env.getModuleIdx? modName
        | throwError "The project did not import {modName}"
      modules := modules.push idx
  if modules.isEmpty then throwError "No moving-window sources were found"
  let mut checked : Array Name := #[]
  let mut runtime : Array Name := #[]
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains idx then
        if ci.isUnsafe || ci.isPartial then
          runtime := runtime.push n
        else
          checked := checked.push n
  if checked.isEmpty then throwError "No declarations were found"
  let mut axioms : NameSet := {}
  for n in checked do
    for ax in ← collectAxioms n do
      axioms := axioms.insert ax
  let axiomNames := axioms.toArray.qsort Name.lt
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let unexpected := axiomNames.filter fun n => !allowed.contains n
  unless unexpected.isEmpty do throwError "Unexpected axioms {unexpected.toList}"
  logInfo m!"{modules.size} moving-window modules, {checked.size} safe declarations, {runtime.size} excluded compiler/runtime declarations. Transitive axioms: {axiomNames.toList}"

#print axioms ABCFormal.MovingWindow.exact_unitary_twilight
