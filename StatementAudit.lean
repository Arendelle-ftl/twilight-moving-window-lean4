import ABCFormal
import Lean.Elab.Command

/-! Cross-check the index of the article and the statement map against the
current compiled environment. Run this from the project root with
`lake env lean StatementAudit.lean`.

`verification/article-index.tsv` is the index of formal results of the article:
entry `L n`, source module and declaration name. `verification/statement-map.tsv`
lists, for each numbered statement, the declarations that state it. A match must
be unique and have the listed source module as its actual module of origin.
The compiled types of the mapped declarations are written to
`verification/statement-types.txt`. -/

private def indexPairs (source : String) : Except String (List (String × String)) := do
  let lines := (source.splitOn "\n").map (·.trimAscii.copy) |>.filter (· != "")
  unless lines.head? == some "entry\tmodule\tdeclaration" do
    throw "Missing or invalid article-index.tsv header."
  lines.tail.mapM fun line => do
    match line.splitOn "\t" with
    | [entry, mod, decl] =>
      unless !entry.isEmpty && !mod.isEmpty && !decl.isEmpty do
        throw s!"Empty article-index field in {line}"
      return (mod, decl)
    | _ => throw s!"Invalid article-index row: {line}"

private def statementPairs (source : String) :
    Except String (List (List (String × String))) := do
  let lines := (source.splitOn "\n").map (·.trimAscii.copy) |>.filter (· != "")
  unless lines.head? == some "number\tlabel\tkind\tdeclarations" do
    throw "Missing or invalid statement-map.tsv header."
  lines.tail.mapM fun line => do
    match line.splitOn "\t" with
    | [number, label, kind, declarations] =>
      let words := (declarations.splitOn " ").filter (· != "")
      unless !number.isEmpty && !label.isEmpty && !kind.isEmpty && !words.isEmpty do
        throw s!"Empty statement-map field in {line}"
      words.mapM fun word => do
        match word.splitOn "/" with
        | [mod, decl] =>
          unless !mod.isEmpty && !decl.isEmpty do throw s!"Invalid statement-map endpoint {word}"
          return (mod, decl)
        | _ => throw s!"Invalid statement-map endpoint {word}"
    | _ => throw s!"Invalid statement-map row: {line}"

open Lean Elab Command in
run_elab do
  let index ← ofExcept <| indexPairs (← IO.FS.readFile "verification/article-index.tsv")
  if index.isEmpty then throwError "The article index is empty."
  unless index.length == index.eraseDups.length do throwError "Duplicate Lean index entry."
  let rows ← ofExcept <| statementPairs (← IO.FS.readFile "verification/statement-map.tsv")
  if rows.isEmpty then throwError "The numbered statement map is empty."
  for key in rows.flatten do
    unless index.contains key do throwError "Statement-map endpoint absent from index: {key}"
  let env ← getEnv
  let mut names : Std.HashMap Nat (Array Name) := {}
  for (n, info) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]!.getRoot == `ABCFormal &&
          !info.isUnsafe && !info.isPartial then
        names := names.insert idx.toNat ((names.getD idx.toNat #[]).push n)
  let mut resolved : List ((String × String) × Name) := []
  let mut problems : Array String := #[]
  for (mod, decl) in (index ++ rows.flatten).eraseDups do
    let some idx := env.getModuleIdx? (.str `ABCFormal mod)
      | throwError "The index lists an unimported module: {mod}."
    let found := (names.getD idx.toNat #[]).filter fun n => n.toString == decl || n.toString.endsWith ("." ++ decl)
    if found.size == 1 then
      resolved := ((mod, decl),found[0]!) :: resolved
    else
      problems := problems.push s!"Expected one safe declaration for {mod}.{decl}, found {found.toList}."
  unless problems.isEmpty do
    throwError "{String.intercalate "\n" problems.toList}"
  let mut output := "Compiled statement types in the order of verification/statement-map.tsv.\n"
  let mapSource ← IO.FS.readFile "verification/statement-map.tsv"
  let lines := (mapSource.splitOn "\n").tail.filter (· != "")
  for (line, row) in lines.zip rows do
    output := output ++ "\n## " ++ String.intercalate "  " ((line.splitOn "\t").take 3) ++ "\n"
    for key in row do
      let some (_, name) := resolved.find? (fun item => item.1 == key)
        | throwError "Missing declaration type for {key}."
      let c ← getConstInfo name
      let fmt ← Meta.ppExpr c.type
      let ty := fmt.pretty 110
      output := output ++ "\n" ++ name.toString ++ "\n" ++ ty ++ "\n"
  IO.FS.writeFile "verification/statement-types.txt" output
  logInfo m!"{index.length} distinct index entries and {rows.flatten.length} endpoint references from {rows.length} numbered statement rows checked against their compiled modules."
