module
public meta import Lean.Elab.Command
import all AnchorCut.CutBounds
import all AnchorCut.Defs
import all AnchorCut.GadgetScores
import all AnchorCut.HardBridge
import all AnchorCut.RawScores
import all AnchorCut.Results
import all AnchorCut.Solution

open Lean Elab Command
namespace Audit
meta def results : List (String × Name) :=
  [("label", ``AnchorCut.capacity_nonnegative),
   ("label", ``AnchorCut.snap_pair),
   ("label", ``AnchorCut.normalization),
   ("label", ``AnchorCut.canonical_score),
   ("alg", ``AnchorCut.binary_cut),
   ("alg", ``AnchorCut.two_approximation),
   ("hard", ``AnchorCut.isolating_normalization),
   ("hard", ``AnchorCut.partition_boundaries),
   ("hard", ``AnchorCut.degree_sum),
   ("hard", ``AnchorCut.recolor_cost),
   ("hard", ``AnchorCut.pin_value),
   ("hard", ``AnchorCut.graph_edge_value),
   ("hard", ``AnchorCut.auxiliary_minimum),
   ("hard", ``AnchorCut.decoded),
   ("hard", ``AnchorCut.hardness_identity),
   ("hard", ``AnchorCut.reduction_constants)]
meta def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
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
    if (`AnchorCut).isPrefixOf m && m != `AnchorCut.Challenge then
      for n in d.constNames do library := library.insert n
  let mut bad : Array Name := #[]
  for n in library do
    let axioms ← liftCoreM <| collectAxioms n
    if axioms.any (fun a => !standard.contains a) then bad := bad.push n
  for (_,n) in results do
    let axioms ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axioms}"
  unless bad.isEmpty do throwError m!"Nonstandard axioms: {bad}"
  logInfo m!"Audited {library.size} library declarations including private/generated helpers; only standard axioms."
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
        if library.contains x then stack := (used env x).toList ++ stack
    rows := rows.push (s!"{label}\t{n}\t{label}" ++
      if found.isEmpty then "" else "\t" ++ String.intercalate "," (found.toList.map toString))
  IO.FS.createDirAll "../checks/runtime"
  IO.FS.writeFile "../checks/runtime/route-deps.tsv" (String.intercalate "\n" rows.toList ++ "\n")
  logInfo m!"Recorded routes for {results.length} original targets."
end Audit
