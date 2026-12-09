import ABCFormal
open Lean Elab Command Meta

/-! Export the dependency graph of every project constant to `verification/depgraph.jsonl`.
Run from the project root: `lake env lean scripts/DepGraph.lean`. -/


def isProjMod (n : Name) : Bool :=
  n.getRoot == `Twilight || n.getRoot == `TwilightExtensions || n.getRoot == `ABCFormal

def projModOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | none => none
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    if isProjMod m then some m else none

def usedC (ci : ConstantInfo) : Array Name := Id.run do
  let mut s := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then
    s := s ++ v.getUsedConstants
  match ci with
  | .inductInfo v => s := s ++ v.ctors.toArray
  | .ctorInfo v => s := s.push v.induct
  | .recInfo v => s := s ++ v.all.toArray
  | _ => pure ()
  return s

def esc (s : String) : String :=
  s.foldl (fun acc c => if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\" else acc.push c) ""

elab "#depgraph" : command => do
  let env ← getEnv
  let mut out : Array String := #[]
  let mut cnt := 0
  for (n, ci) in env.constants.map₁.toList do
    match projModOf env n with
    | none => pure ()
    | some m =>
      cnt := cnt + 1
      let rng ← liftCoreM <| findDeclarationRanges? n
      let (l1, l2) := match rng with
        | some r => (r.range.pos.line, r.range.endPos.line)
        | none => (0, 0)
      let deps := (usedC ci).filter (fun d => (projModOf env d).isSome && d != n)
      let depsU := deps.toList.eraseDups
      let kind := match ci with
        | .thmInfo _ => "thm" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
      let isInst ← liftCoreM <| Meta.MetaM.run' (isInstance n)
      let depStr := String.intercalate "," (depsU.map fun d => "\"" ++ esc d.toString ++ "\"")
      out := out.push s!"\{\"n\":\"{esc n.toString}\",\"m\":\"{m}\",\"l1\":{l1},\"l2\":{l2},\"k\":\"{kind}\",\"inst\":{if isInst then "true" else "false"},\"deps\":[{depStr}]}"
  IO.FS.writeFile "verification/depgraph.jsonl" (String.intercalate "\n" out.toList ++ "\n")
  logInfo m!"{cnt} project constants"

#depgraph
