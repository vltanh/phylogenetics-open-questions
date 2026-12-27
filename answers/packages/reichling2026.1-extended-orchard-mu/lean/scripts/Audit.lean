module
public meta import Lean.Elab.Command
import all WeightedOrchardMu
import all WeightedOrchardMu.Anchors
import all WeightedOrchardMu.Compact
import all WeightedOrchardMu.Defs
import all WeightedOrchardMu.Front
import all WeightedOrchardMu.OpenGoals
import all WeightedOrchardMu.Peel
import all WeightedOrchardMu.PeelDefs
import all WeightedOrchardMu.Proofs
import all WeightedOrchardMu.Reindex
import all WeightedOrchardMu.Solution

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

meta def paperResults : List (String × Name) :=
  [("lem:term", ``WeightedOrchardMu.terminal_reticulation_weight),
   ("lem:loss", ``WeightedOrchardMu.retained_endpoint_weight_loss),
   ("thm:compact", ``WeightedOrchardMu.compact_injective)]

elab "#verify_weightedorchardmu" : command => do
  let env ← getEnv
  let included : List Name := [`WeightedOrchardMu, `WeightedOrchardMu.Anchors, `WeightedOrchardMu.Compact, `WeightedOrchardMu.Defs, `WeightedOrchardMu.Front, `WeightedOrchardMu.OpenGoals, `WeightedOrchardMu.Peel, `WeightedOrchardMu.PeelDefs, `WeightedOrchardMu.Proofs, `WeightedOrchardMu.Reindex, `WeightedOrchardMu.Solution]
  let required : List Name := [`WeightedOrchardMuChallenge.terminal_reticulation_weight, `WeightedOrchardMuChallenge.retained_endpoint_weight_loss, `WeightedOrchardMuChallenge.compact_injective]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_weightedorchardmu
