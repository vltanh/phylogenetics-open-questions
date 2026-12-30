module
public meta import Lean.Elab.Command
import all VisibleObstruction
import all VisibleObstruction.Consensus
import all VisibleObstruction.Defs
import all VisibleObstruction.Graph
import all VisibleObstruction.Main
import all VisibleObstruction.MetricCapacity
import all VisibleObstruction.Orchard
import all VisibleObstruction.OrchardDefs
import all VisibleObstruction.Rigidity
import all VisibleObstruction.Solution
import all VisibleObstruction.Tables
import all VisibleObstruction.VoteDefs
import all VisibleObstruction.Voting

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
  [("lem:graph", ``VisibleObstruction.witness_valid),
   ("lem:graph", ``VisibleObstruction.witness_reticulation_visible),
   ("lem:graph", ``VisibleObstruction.exactly_two_reticulations),
   ("lem:graph", ``VisibleObstruction.witness_not_tree_child),
   ("lem:graph", ``VisibleObstruction.witness_display),
   ("lem:graph", ``VisibleObstruction.witness_displays_inputs),
   ("lem:graph", ``VisibleObstruction.common_cluster_in_inputs),
   ("lem:graph", ``VisibleObstruction.distinct_inputs),
   ("lem:graph", ``VisibleObstruction.input_rf_distances),
   ("lem:capacity", ``VisibleObstruction.display_count_bound),
   ("lem:capacity", ``VisibleObstruction.rf_triangle),
   ("lem:capacity", ``VisibleObstruction.zero_bit_error_lower),
   ("lem:capacity", ``VisibleObstruction.one_bit_error_lower),
   ("lem:capacity", ``VisibleObstruction.weighted_lower),
   ("lem:rigid", ``VisibleObstruction.witness_not_separated),
   ("lem:rigid", ``VisibleObstruction.no_long_order_path),
   ("lem:rigid", ``VisibleObstruction.all_order_sequences_fixed),
   ("lem:rigid", ``VisibleObstruction.no_separated_reordering),
   ("prop:orchard", ``VisibleObstruction.orchard_states_valid),
   ("prop:orchard", ``VisibleObstruction.orchard_complete_reduction),
   ("prop:orchard", ``VisibleObstruction.witness_is_orchard),
   ("thm:opt", ``VisibleObstruction.networkCost_attained),
   ("thm:opt", ``VisibleObstruction.at_least_two_reticulations),
   ("thm:opt", ``VisibleObstruction.exact_network_optimum),
   ("thm:opt", ``VisibleObstruction.source_optimal_iff),
   ("cor:negative", ``VisibleObstruction.unit_weight_counterexample),
   ("cor:negative", ``VisibleObstruction.essential_incoming),
   ("cor:negative", ``VisibleObstruction.rigid_optimum),
   ("thm:sep", ``VisibleObstruction.separated_optimum),
   ("thm:sep", ``VisibleObstruction.consensus_nearest),
   ("thm:votes", ``VisibleObstruction.vote_sum),
   ("thm:votes", ``VisibleObstruction.majority_exact),
   ("thm:votes", ``VisibleObstruction.omissions_paid),
   ("thm:votes", ``VisibleObstruction.best_decoder),
   ("thm:budget", ``VisibleObstruction.nearest_budget),
   ("thm:budget", ``VisibleObstruction.tight_consensus)]

elab "#verify_visibleobstruction" : command => do
  let env ← getEnv
  let included : List Name := [`VisibleObstruction, `VisibleObstruction.Consensus, `VisibleObstruction.Defs, `VisibleObstruction.Graph, `VisibleObstruction.Main, `VisibleObstruction.MetricCapacity, `VisibleObstruction.Orchard, `VisibleObstruction.OrchardDefs, `VisibleObstruction.Rigidity, `VisibleObstruction.Solution, `VisibleObstruction.Tables, `VisibleObstruction.VoteDefs, `VisibleObstruction.Voting]
  let required : List Name := [`VisibleObstructionChallenge.witness_valid, `VisibleObstructionChallenge.witness_reticulation_visible, `VisibleObstructionChallenge.exactly_two_reticulations, `VisibleObstructionChallenge.witness_not_tree_child, `VisibleObstructionChallenge.witness_display, `VisibleObstructionChallenge.witness_displays_inputs, `VisibleObstructionChallenge.common_cluster_in_inputs, `VisibleObstructionChallenge.distinct_inputs, `VisibleObstructionChallenge.input_rf_distances, `VisibleObstructionChallenge.display_count_bound, `VisibleObstructionChallenge.rf_triangle, `VisibleObstructionChallenge.zero_bit_error_lower, `VisibleObstructionChallenge.one_bit_error_lower, `VisibleObstructionChallenge.weighted_lower, `VisibleObstructionChallenge.witness_not_separated, `VisibleObstructionChallenge.no_long_order_path, `VisibleObstructionChallenge.all_order_sequences_fixed, `VisibleObstructionChallenge.no_separated_reordering, `VisibleObstructionChallenge.orchard_states_valid, `VisibleObstructionChallenge.orchard_complete_reduction, `VisibleObstructionChallenge.witness_is_orchard, `VisibleObstructionChallenge.networkCost_attained, `VisibleObstructionChallenge.at_least_two_reticulations, `VisibleObstructionChallenge.exact_network_optimum, `VisibleObstructionChallenge.source_optimal_iff, `VisibleObstructionChallenge.unit_weight_counterexample, `VisibleObstructionChallenge.essential_incoming, `VisibleObstructionChallenge.rigid_optimum, `VisibleObstructionChallenge.separated_optimum, `VisibleObstructionChallenge.consensus_nearest, `VisibleObstructionChallenge.vote_sum, `VisibleObstructionChallenge.majority_exact, `VisibleObstructionChallenge.omissions_paid, `VisibleObstructionChallenge.best_decoder, `VisibleObstructionChallenge.nearest_budget, `VisibleObstructionChallenge.tight_consensus]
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

#verify_visibleobstruction
