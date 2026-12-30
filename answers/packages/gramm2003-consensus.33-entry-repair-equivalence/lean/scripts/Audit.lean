module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all EntryRepair
import all EntryRepair.Defs
import all EntryRepair.DeletionDefs
import all EntryRepair.Equivalence
import all EntryRepair.Graph
import all EntryRepair.Main
import all EntryRepair.Padding
import all EntryRepair.PaddingDefs
import all EntryRepair.Protected
import all EntryRepair.Removals
import all EntryRepair.Solution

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
  [("thm:equivalence", ``EntryRepair.weighted_budget_equivalence),
   ("thm:equivalence", ``EntryRepair.repair_sameSupport),
   ("thm:equivalence", ``EntryRepair.repair_fits),
   ("thm:equivalence", ``EntryRepair.repair_cost_le_erasure),
   ("thm:equivalence", ``EntryRepair.erase_changes_fits),
   ("thm:equivalence", ``EntryRepair.erase_changes_cost_eq),
   ("thm:partition", ``EntryRepair.consistent_iff_fits),
   ("thm:induced", ``EntryRepair.erase_graph_induced),
   ("thm:induced", ``EntryRepair.graphAdj_symmetric),
   ("thm:induced", ``EntryRepair.graphAdj_irreflexive),
   ("thm:graph", ``EntryRepair.erased_graph_iff_assembly),
   ("thm:graph", ``EntryRepair.removal_budget_iff_graph),
   ("thm:graph", ``EntryRepair.twoColorable_iff_partition),
   ("thm:copies", ``EntryRepair.protected_iff_oct),
   ("thm:fragments", ``EntryRepair.row_coloring),
   ("thm:fragments", ``EntryRepair.row_budget_oct),
   ("thm:columns", ``EntryRepair.column_coloring),
   ("thm:columns", ``EntryRepair.column_budget_oct),
   ("thm:entries", ``EntryRepair.actual_cost),
   ("thm:entries", ``EntryRepair.entry_coloring),
   ("thm:entries", ``EntryRepair.entry_budget_oct),
   ("thm:gap", ``EntryRepair.single_gap),
   ("thm:gap", ``EntryRepair.pad_budget)]

elab "#verify_entryrepair" : command => do
  let env ← getEnv
  let included : List Name := [`EntryRepair,
    `EntryRepair.Defs,
    `EntryRepair.DeletionDefs,
    `EntryRepair.Equivalence,
    `EntryRepair.Graph,
    `EntryRepair.Main,
    `EntryRepair.Padding,
    `EntryRepair.PaddingDefs,
    `EntryRepair.Protected,
    `EntryRepair.Removals,
    `EntryRepair.Solution]
  let required : List Name := [`EntryRepairChallenge.weighted_budget_equivalence,
    `EntryRepairChallenge.repair_sameSupport,
    `EntryRepairChallenge.repair_fits,
    `EntryRepairChallenge.repair_cost_le_erasure,
    `EntryRepairChallenge.erase_changes_fits,
    `EntryRepairChallenge.erase_changes_cost_eq,
    `EntryRepairChallenge.consistent_iff_fits,
    `EntryRepairChallenge.erase_graph_induced,
    `EntryRepairChallenge.graphAdj_symmetric,
    `EntryRepairChallenge.graphAdj_irreflexive,
    `EntryRepairChallenge.erased_graph_iff_assembly,
    `EntryRepairChallenge.removal_budget_iff_graph,
    `EntryRepairChallenge.twoColorable_iff_partition,
    `EntryRepairChallenge.protected_iff_oct,
    `EntryRepairChallenge.row_coloring,
    `EntryRepairChallenge.row_budget_oct,
    `EntryRepairChallenge.column_coloring,
    `EntryRepairChallenge.column_budget_oct,
    `EntryRepairChallenge.actual_cost,
    `EntryRepairChallenge.entry_coloring,
    `EntryRepairChallenge.entry_budget_oct,
    `EntryRepairChallenge.single_gap,
    `EntryRepairChallenge.pad_budget]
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

#verify_entryrepair
