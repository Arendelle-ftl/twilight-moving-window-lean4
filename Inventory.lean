import ABCFormal
import Lean.Elab.Command
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst |>.filter fun n =>
    n.toString.startsWith "ABCFormal." || n.toString.startsWith "_private.ABCFormal."
  let safe := names.filter fun n =>
    match env.checked.get.find? n with
    | some ci => !(ci.isUnsafe || ci.isPartial)
    | none => false
  IO.println <| String.intercalate "\n" (safe.map Name.toString |>.mergeSort)
