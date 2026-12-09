import Twilight
import TwilightExtensions
import ABCFormal
import Lean.Util.CollectAxioms

/-!
Run from the package root with `lake env lean FullPaperAudit.lean` after
`lake build`. Every source under the three project libraries must be
reachable from their public root modules. Declaration ownership is determined
by the environment's module index, including for private and generated names.
This audit checks source coverage and the transitive axiom set. The mathematical
interpretation of theorem hypotheses is documented separately in the paper.
-/

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut modules : Array ModuleIdx := #[]
  for root in ["Twilight", "TwilightExtensions", "ABCFormal"] do
    let dir : System.FilePath := root
    let paths := (← dir.walkDir).push (dir.withExtension "lean")
    for path in paths do
      if path.extension == some "lean" then
        let mod := (path.withExtension "").components.foldl Name.str Name.anonymous
        let some idx := env.getModuleIdx? mod
          | throwError "Library entry points do not import source module {mod} at {path}."
        modules := modules.push idx
  let mut safe : Array Name := #[]
  let mut runtime : Nat := 0
  for (n, info) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains idx then
        if info.isUnsafe || info.isPartial then
          runtime := runtime + 1
        else
          safe := safe.push n
  if safe.isEmpty then throwError "No project declarations were found."
  let mut axioms : NameSet := {}
  for n in safe do
    for ax in ← collectAxioms n do
      axioms := axioms.insert ax
  let axiomNames := axioms.toArray.qsort Name.lt
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let unexpected := axiomNames.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError "Unexpected transitive axioms: {unexpected.toList}"
  logInfo m!"{modules.size} project source modules imported; {safe.size} safe project declarations audited; {runtime} unsafe/partial declarations excluded. Transitive axioms: {axiomNames.toList}"
