module
public meta import Lean.Elab.Command
import all WeightedCleaning.Defs
import all WeightedCleaning.Results
import all WeightedCleaning.Solution

open Lean Elab Command

namespace Routes
meta def results : List (String × Name) :=
  [("pair", ``WeightedCleaning.four_cells),
   ("pair", ``WeightedCleaning.reach_bound),
   ("pair", ``WeightedCleaning.realize_load),
   ("pair", ``WeightedCleaning.pareto_lower),
   ("pair", ``WeightedCleaning.interval_test),
   ("hard", ``WeightedCleaning.half_test),
   ("family", ``WeightedCleaning.compatible_family)]

meta def used (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some ci => ci.type.getUsedConstants
  | none => #[]

run_cmd do
  let env ← getEnv
  let mut library : NameSet := {}
  for (m,d) in env.header.moduleNames.zip env.header.moduleData do
    if (`WeightedCleaning).isPrefixOf m && m != `WeightedCleaning.Challenge then
      for n in d.constNames do library := library.insert n
  if library.size != 58 then throwError m!"Expected 58 library declarations, found {library.size}"
  let standardAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  for n in library do
    let axioms ← liftCoreM <| collectAxioms n
    if axioms.any (fun a => !standardAxioms.contains a) then
      throwError m!"Nonstandard axiom in {n}: {axioms}"
  logInfo m!"Enforcing audit passed 58 library declarations with only standard axioms."
  let roots := results.map (·.2)
  let mut rows : Array String := #[]
  for (label,n) in results do
    let mut visited : NameSet := {}
    let mut stack := (used env n).toList
    let mut found : Array Name := #[]
    while true do
      match stack with
      | [] => break
      | x :: rest =>
        stack := rest
        if x == n || visited.contains x then continue
        visited := visited.insert x
        if roots.contains x then
          found := found.push x
          continue
        if library.contains x then
          stack := (used env x).toList ++ stack
    rows := rows.push (s!"{label}\t{n}\t{label}" ++
      if found.isEmpty then "" else "\t" ++ String.intercalate "," (found.toList.map toString))
  IO.FS.createDirAll "../checks/runtime"
  IO.FS.writeFile "../checks/runtime/route-deps.tsv" (String.intercalate "\n" rows.toList ++ "\n")
  logInfo m!"Recorded numbered-result routes for {results.length} explicit statement/core correspondences."
end Routes
