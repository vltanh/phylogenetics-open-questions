module
public meta import Lean.Elab.Command
import all SubnetworkRepair
import all SubnetworkRepair.Gall
import all SubnetworkRepair.GallDefs
import all SubnetworkRepair.GallRepair
import all SubnetworkRepair.Graph
import all SubnetworkRepair.Joint
import all SubnetworkRepair.Main
import all SubnetworkRepair.Merger
import all SubnetworkRepair.MergerDefs
import all SubnetworkRepair.Model
import all SubnetworkRepair.Solution
import all SubnetworkRepair.Unit
import all SubnetworkRepair.Weights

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
  [("prop:size", ``SubnetworkRepairProof.binary_size),
   ("prop:size", ``SubnetworkRepairProof.binary_bound),
   ("thm:max", ``SubnetworkRepairProof.finite_winner),
   ("thm:max", ``SubnetworkRepairProof.retained_optimal),
   ("lem:reserve", ``SubnetworkRepairProof.reserve_criterion),
   ("thm:uniform", ``SubnetworkRepairProof.uniform_repair),
   ("prop:joint", ``SubnetworkRepairProof.joint_provenance),
   ("prop:joint", ``SubnetworkRepairProof.joint_margin),
   ("lem:partition", ``SubnetworkRepairProof.unit_budget_partition_criterion),
   ("thm:unit", ``SubnetworkRepairProof.unit_robustness),
   ("lem:propagate", ``SubnetworkRepairProof.trinet_disagreement_propagates),
   ("thm:distance", ``SubnetworkRepairProof.exact_minimum_hamming),
   ("thm:ambiguity", ``SubnetworkRepairProof.exact_unit_ambiguity),
   ("thm:weighted", ``SubnetworkRepairProof.weighted_ambiguity_criterion),
   ("thm:weighted", ``SubnetworkRepairProof.weighted_threshold),
   ("prop:sum", ``SubnetworkRepairProof.subset_sum_formula),
   ("lem:majority", ``SubnetworkRepairProof.unit_majority_after_erasures),
   ("lem:majority", ``SubnetworkRepairProof.weighted_majority_without_ambiguous_partition),
   ("thm:vote", ``SubnetworkRepairProof.weighted_majority_identifies_each_trinet),
   ("thm:vote", ``SubnetworkRepairProof.local_repair),
   ("thm:vote", ``SubnetworkRepairProof.weighted_repair),
   ("lem:gall", ``SubnetworkRepairProof.gall_projection),
   ("lem:gall", ``SubnetworkRepairProof.gall_encoding),
   ("lem:swap", ``SubnetworkRepairProof.gall_swap),
   ("thm:gall", ``SubnetworkRepairProof.gall_distance),
   ("thm:gall", ``SubnetworkRepairProof.gall_uniform),
   ("thm:gall", ``SubnetworkRepairProof.gall_repair)]

elab "#verify_repair" : command => do
  let env ← getEnv
  let included : List Name := [`SubnetworkRepair, `SubnetworkRepair.Gall, `SubnetworkRepair.GallDefs, `SubnetworkRepair.GallRepair, `SubnetworkRepair.Graph, `SubnetworkRepair.Joint, `SubnetworkRepair.Main, `SubnetworkRepair.Merger, `SubnetworkRepair.MergerDefs, `SubnetworkRepair.Model, `SubnetworkRepair.Solution, `SubnetworkRepair.Unit, `SubnetworkRepair.Weights]
  let required : List Name := [`SubnetworkRepairDraft.binary_size, `SubnetworkRepairDraft.binary_bound, `SubnetworkRepairDraft.finite_winner, `SubnetworkRepairDraft.retained_optimal, `SubnetworkRepairDraft.reserve_criterion, `SubnetworkRepairDraft.uniform_repair, `SubnetworkRepairDraft.joint_provenance, `SubnetworkRepairDraft.joint_margin, `SubnetworkRepairDraft.unit_budget_partition_criterion, `SubnetworkRepairDraft.unit_robustness, `SubnetworkRepairDraft.trinet_disagreement_propagates, `SubnetworkRepairDraft.exact_minimum_hamming, `SubnetworkRepairDraft.exact_unit_ambiguity, `SubnetworkRepairDraft.weighted_ambiguity_criterion, `SubnetworkRepairDraft.weighted_threshold, `SubnetworkRepairDraft.subset_sum_formula, `SubnetworkRepairDraft.unit_majority_after_erasures, `SubnetworkRepairDraft.weighted_majority_without_ambiguous_partition, `SubnetworkRepairDraft.weighted_majority_identifies_each_trinet, `SubnetworkRepairDraft.local_repair, `SubnetworkRepairDraft.weighted_repair, `SubnetworkRepairDraft.gall_projection, `SubnetworkRepairDraft.gall_encoding, `SubnetworkRepairDraft.gall_swap, `SubnetworkRepairDraft.gall_distance, `SubnetworkRepairDraft.gall_uniform, `SubnetworkRepairDraft.gall_repair]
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

#verify_repair
