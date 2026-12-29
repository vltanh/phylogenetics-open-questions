module
public meta import Lean.Elab.Command
import all SoftCluster
import all SoftCluster.Closure
import all SoftCluster.Defs
import all SoftCluster.Exchange
import all SoftCluster.ExchangeDefs
import all SoftCluster.Greedy
import all SoftCluster.GreedyDefs
import all SoftCluster.Hierarchy
import all SoftCluster.Main
import all SoftCluster.PairDefs
import all SoftCluster.Pairs
import all SoftCluster.Partitions
import all SoftCluster.Quotient
import all SoftCluster.QuotientDefs
import all SoftCluster.RunDefs
import all SoftCluster.Runs
import all SoftCluster.SinkRunDefs
import all SoftCluster.SinkRuns
import all SoftCluster.Sinks
import all SoftCluster.Solution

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
  [("thm:bridge", ``SoftCluster.soft_cluster_iff),
   ("thm:bridge", ``SoftCluster.common_soft_cluster_iff),
   ("lem:force", ``SoftCluster.crossing_forces),
   ("lem:force", ``SoftCluster.crossing_grows),
   ("thm:closure", ``SoftCluster.closureFuel_terminates),
   ("thm:closure", ``SoftCluster.closure_spec),
   ("thm:closure", ``SoftCluster.terminal_run_unique),
   ("thm:closure", ``SoftCluster.closure_monotone),
   ("thm:closure", ``SoftCluster.closure_idempotent),
   ("thm:pairs", ``SoftCluster.pair_candidate_spec),
   ("thm:pairs", ``SoftCluster.minimal_is_pair_closure),
   ("thm:pairs", ``SoftCluster.minimal_candidates_exact),
   ("thm:pairs", ``SoftCluster.minimum_candidates_exact),
   ("thm:strong", ``SoftCluster.stable_inter),
   ("thm:strong", ``SoftCluster.stable_sdiff_of_crossing),
   ("thm:strong", ``SoftCluster.minimal_large_is_strong),
   ("thm:twins", ``SoftCluster.pair_exchange),
   ("thm:exchange", ``SoftCluster.minimal_exchange),
   ("thm:exchange", ``SoftCluster.maximum_contains_minimal),
   ("thm:quotient", ``SoftCluster.stable_quotient_iff),
   ("thm:quotient", ``SoftCluster.contracted_input_hierarchy),
   ("thm:quotient", ``SoftCluster.quotient_admissible),
   ("thm:quotient", ``SoftCluster.lift_admissible),
   ("thm:quotient", ``SoftCluster.quotient_card),
   ("thm:quotient", ``SoftCluster.quotient_card_lt),
   ("thm:quotient", ``SoftCluster.lift_project_eq),
   ("thm:greedy", ``SoftCluster.greedy_run_exists),
   ("thm:greedy", ``SoftCluster.greedy_run_optimal),
   ("thm:greedy", ``SoftCluster.greedy_lengths_equal),
   ("thm:loss", ``SoftCluster.legal_zero),
   ("thm:loss", ``SoftCluster.lift_legal),
   ("thm:loss", ``SoftCluster.skipped_lift),
   ("thm:loss", ``SoftCluster.legal_run_hierarchy),
   ("thm:loss", ``SoftCluster.legal_run_deficit),
   ("lem:top", ``SoftCluster.top_side_exists),
   ("lem:top", ``SoftCluster.top_side_arc),
   ("thm:reach", ``SoftCluster.reach_iff),
   ("thm:reach", ``SoftCluster.reach_closure),
   ("thm:projection", ``SoftCluster.image_stable),
   ("thm:projection", ``SoftCluster.inverse_stable),
   ("thm:projection", ``SoftCluster.partition_step),
   ("thm:projection", ``SoftCluster.partition_id),
   ("thm:projection", ``SoftCluster.image_close),
   ("thm:sink", ``SoftCluster.reach_live),
   ("thm:sink", ``SoftCluster.live_size),
   ("thm:sink", ``SoftCluster.sink_minimal),
   ("thm:sink", ``SoftCluster.sink_inside),
   ("thm:sink", ``SoftCluster.sinks_exact),
   ("thm:sink", ``SoftCluster.sink_minimum),
   ("thm:sink", ``SoftCluster.sink_score),
   ("thm:sink", ``SoftCluster.sink_weight),
   ("thm:sink", ``SoftCluster.sink_endpoints),
   ("lem:persist", ``SoftCluster.minimal_size_preserved),
   ("lem:persist", ``SoftCluster.sink_persists),
   ("thm:algorithm", ``SoftCluster.sink_run_greedy),
   ("thm:algorithm", ``SoftCluster.greedy_run_sink),
   ("thm:algorithm", ``SoftCluster.sink_run_iff),
   ("thm:algorithm", ``SoftCluster.sink_optimal)]

elab "#verify_softcluster" : command => do
  let env ← getEnv
  let included : List Name := [`SoftCluster,
    `SoftCluster.Closure,
    `SoftCluster.Defs,
    `SoftCluster.Exchange,
    `SoftCluster.ExchangeDefs,
    `SoftCluster.Greedy,
    `SoftCluster.GreedyDefs,
    `SoftCluster.Hierarchy,
    `SoftCluster.Main,
    `SoftCluster.PairDefs,
    `SoftCluster.Pairs,
    `SoftCluster.Partitions,
    `SoftCluster.Quotient,
    `SoftCluster.QuotientDefs,
    `SoftCluster.RunDefs,
    `SoftCluster.Runs,
    `SoftCluster.SinkRunDefs,
    `SoftCluster.SinkRuns,
    `SoftCluster.Sinks,
    `SoftCluster.Solution]
  let required : List Name := [`SoftClusterChallenge.soft_cluster_iff,
    `SoftClusterChallenge.common_soft_cluster_iff,
    `SoftClusterChallenge.crossing_forces,
    `SoftClusterChallenge.crossing_grows,
    `SoftClusterChallenge.closureFuel_terminates,
    `SoftClusterChallenge.closure_spec,
    `SoftClusterChallenge.terminal_run_unique,
    `SoftClusterChallenge.closure_monotone,
    `SoftClusterChallenge.closure_idempotent,
    `SoftClusterChallenge.pair_candidate_spec,
    `SoftClusterChallenge.minimal_is_pair_closure,
    `SoftClusterChallenge.minimal_candidates_exact,
    `SoftClusterChallenge.minimum_candidates_exact,
    `SoftClusterChallenge.stable_inter,
    `SoftClusterChallenge.stable_sdiff_of_crossing,
    `SoftClusterChallenge.minimal_large_is_strong,
    `SoftClusterChallenge.pair_exchange,
    `SoftClusterChallenge.minimal_exchange,
    `SoftClusterChallenge.maximum_contains_minimal,
    `SoftClusterChallenge.stable_quotient_iff,
    `SoftClusterChallenge.contracted_input_hierarchy,
    `SoftClusterChallenge.quotient_admissible,
    `SoftClusterChallenge.lift_admissible,
    `SoftClusterChallenge.quotient_card,
    `SoftClusterChallenge.quotient_card_lt,
    `SoftClusterChallenge.lift_project_eq,
    `SoftClusterChallenge.greedy_run_exists,
    `SoftClusterChallenge.greedy_run_optimal,
    `SoftClusterChallenge.greedy_lengths_equal,
    `SoftClusterChallenge.legal_zero,
    `SoftClusterChallenge.lift_legal,
    `SoftClusterChallenge.skipped_lift,
    `SoftClusterChallenge.legal_run_hierarchy,
    `SoftClusterChallenge.legal_run_deficit,
    `SoftClusterChallenge.top_side_exists,
    `SoftClusterChallenge.top_side_arc,
    `SoftClusterChallenge.reach_iff,
    `SoftClusterChallenge.reach_closure,
    `SoftClusterChallenge.image_stable,
    `SoftClusterChallenge.inverse_stable,
    `SoftClusterChallenge.partition_step,
    `SoftClusterChallenge.partition_id,
    `SoftClusterChallenge.image_close,
    `SoftClusterChallenge.reach_live,
    `SoftClusterChallenge.live_size,
    `SoftClusterChallenge.sink_minimal,
    `SoftClusterChallenge.sink_inside,
    `SoftClusterChallenge.sinks_exact,
    `SoftClusterChallenge.sink_minimum,
    `SoftClusterChallenge.sink_score,
    `SoftClusterChallenge.sink_weight,
    `SoftClusterChallenge.sink_endpoints,
    `SoftClusterChallenge.minimal_size_preserved,
    `SoftClusterChallenge.sink_persists,
    `SoftClusterChallenge.sink_run_greedy,
    `SoftClusterChallenge.greedy_run_sink,
    `SoftClusterChallenge.sink_run_iff,
    `SoftClusterChallenge.sink_optimal]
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

#verify_softcluster
