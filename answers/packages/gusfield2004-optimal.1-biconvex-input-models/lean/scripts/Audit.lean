module
public meta import Lean.Elab.Command
import all BiconvexInput
import all BiconvexInput.Connected
import all BiconvexInput.CoverDefs
import all BiconvexInput.Defs
import all BiconvexInput.Dense
import all BiconvexInput.EndpointDefs
import all BiconvexInput.EndpointOrder
import all BiconvexInput.Exchange
import all BiconvexInput.Graphs
import all BiconvexInput.Hidden
import all BiconvexInput.Lists
import all BiconvexInput.Main
import all BiconvexInput.Necessity
import all BiconvexInput.PortDefs
import all BiconvexInput.Ports
import all BiconvexInput.Prefixes
import all BiconvexInput.Probe
import all BiconvexInput.ProbeDefs
import all BiconvexInput.Queries
import all BiconvexInput.Recognition
import all BiconvexInput.ScanDefs
import all BiconvexInput.Schedule
import all BiconvexInput.Shift
import all BiconvexInput.SiteDefs
import all BiconvexInput.SiteGraphs
import all BiconvexInput.Sites
import all BiconvexInput.Solution
import all BiconvexInput.Stair
import all BiconvexInput.StairDefs
import all BiconvexInput.Sufficiency
import all BiconvexInput.Sweep
import all BiconvexInput.SwitchDefs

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
  [("lem:shape", ``BiconvexInput.columns_iff),
   ("lem:shape", ``BiconvexInput.shape_columns),
   ("lem:shape", ``BiconvexInput.prefix_side),
   ("lem:shape", ``BiconvexInput.prefix_convex),
   ("lem:shape", ``BiconvexInput.columns_shape),
   ("thm:criterion", ``BiconvexInput.choose_anchors),
   ("thm:criterion", ``BiconvexInput.outer_end),
   ("thm:criterion", ``BiconvexInput.shape_obstruction),
   ("thm:criterion", ``BiconvexInput.endpoint_injective),
   ("thm:criterion", ``BiconvexInput.endpoint_blocks),
   ("thm:criterion", ``BiconvexInput.endpoint_shape),
   ("thm:criterion", ``BiconvexInput.endpoint_order),
   ("thm:criterion", ``BiconvexInput.endpoint_criterion),
   ("lem:schedule", ``BiconvexInput.first_available),
   ("lem:schedule", ``BiconvexInput.greedy_step),
   ("lem:schedule", ``BiconvexInput.greedy_schedule),
   ("thm:cover", ``BiconvexInput.mark_rule),
   ("thm:cover", ``BiconvexInput.marked_owner),
   ("thm:cover", ``BiconvexInput.sweep_covers),
   ("thm:cover", ``BiconvexInput.sweep_size),
   ("thm:cover", ``BiconvexInput.schedule_bound),
   ("thm:cover", ``BiconvexInput.compact_cover),
   ("lem:cert", ``BiconvexInput.connected_of_hub),
   ("lem:cert", ``BiconvexInput.connected_mono),
   ("lem:cert", ``BiconvexInput.matching_lower_bound),
   ("lem:cert", ``BiconvexInput.cover_unique),
   ("lem:entry", ``BiconvexInput.coverBase_connected),
   ("lem:entry", ``BiconvexInput.coverPlus_connected),
   ("lem:entry", ``BiconvexInput.coverBase_chain),
   ("lem:entry", ``BiconvexInput.coverPlus_chain),
   ("lem:entry", ``BiconvexInput.coverBase_biconvex),
   ("lem:entry", ``BiconvexInput.specialRank_injective),
   ("lem:entry", ``BiconvexInput.coverPlus_biconvex),
   ("lem:entry", ``BiconvexInput.coverBase_number),
   ("lem:entry", ``BiconvexInput.coverPlus_number),
   ("lem:entry", ``BiconvexInput.cover_family),
   ("lem:entry", ``BiconvexInput.recognitionBase_biconvex),
   ("lem:entry", ``BiconvexInput.recognitionBase_connected),
   ("lem:entry", ``BiconvexInput.recognitionPlus_connected),
   ("lem:entry", ``BiconvexInput.six_cycle_obstruction),
   ("lem:entry", ``BiconvexInput.recognitionPlus_not_biconvex),
   ("lem:entry", ``BiconvexInput.recognition_family),
   ("lem:entry", ``BiconvexInput.approximation_gap),
   ("lem:queries", ``BiconvexInput.transcript_stability),
   ("lem:queries", ``BiconvexInput.eval_eq_of_unqueried),
   ("lem:queries", ``BiconvexInput.deterministic_query_bound),
   ("lem:queries", ``BiconvexInput.randomized_query_bound),
   ("thm:entry", ``BiconvexInput.coverCell_injective),
   ("thm:entry", ``BiconvexInput.recognitionCell_injective),
   ("thm:entry", ``BiconvexInput.cover_oneChange),
   ("thm:entry", ``BiconvexInput.recognition_oneChange),
   ("thm:entry", ``BiconvexInput.cover_deterministic_bound),
   ("thm:entry", ``BiconvexInput.recognition_deterministic_bound),
   ("thm:entry", ``BiconvexInput.cover_randomized_bound),
   ("thm:entry", ``BiconvexInput.recognition_randomized_bound),
   ("thm:sites", ``BiconvexInput.separate_sites),
   ("thm:sites", ``BiconvexInput.cross_conflict),
   ("thm:sites", ``BiconvexInput.conflict_graph),
   ("thm:sites", ``BiconvexInput.site_injective),
   ("thm:sites", ``BiconvexInput.site_change),
   ("thm:sites", ``BiconvexInput.sequence_deterministic),
   ("thm:sites", ``BiconvexInput.sequence_randomized),
   ("thm:sites", ``BiconvexInput.cover_sites),
   ("thm:sites", ``BiconvexInput.recognition_sites),
   ("lem:twins", ``BiconvexInput.labels_injective),
   ("lem:twins", ``BiconvexInput.row_neighbors),
   ("lem:twins", ``BiconvexInput.col_neighbors),
   ("lem:twins", ``BiconvexInput.list_degrees),
   ("lem:twins", ``BiconvexInput.twin_connected),
   ("lem:twins", ``BiconvexInput.cycle_obstruction),
   ("lem:twins", ``BiconvexInput.toggle_not_biconvex),
   ("lem:twins", ``BiconvexInput.blank_biconvex),
   ("lem:twins", ``BiconvexInput.switched_answers),
   ("thm:sorted", ``BiconvexInput.toggle_change),
   ("thm:sorted", ``BiconvexInput.list_deterministic),
   ("thm:sorted", ``BiconvexInput.list_randomized),
   ("thm:sorted", ``BiconvexInput.read_entry),
   ("thm:sorted", ``BiconvexInput.probe_cell),
   ("thm:sorted", ``BiconvexInput.probe_simulation),
   ("thm:sorted", ``BiconvexInput.sorted_list_bound),
   ("thm:sorted", ``BiconvexInput.sorted_list_randomized),
   ("thm:stair", ``BiconvexInput.consistent_graph),
   ("thm:stair", ``BiconvexInput.stair_order),
   ("thm:stair", ``BiconvexInput.stair_biconvex),
   ("thm:stair", ``BiconvexInput.stair_diagonal),
   ("thm:stair", ``BiconvexInput.switch_rows),
   ("thm:stair", ``BiconvexInput.shifted_biconvex),
   ("thm:stair", ``BiconvexInput.stair_cover),
   ("thm:stair", ``BiconvexInput.shifted_upper),
   ("thm:stair", ``BiconvexInput.shifted_matching),
   ("thm:stair", ``BiconvexInput.shifted_cover),
   ("thm:stair", ``BiconvexInput.band_connected),
   ("thm:stair", ``BiconvexInput.stair_connected),
   ("thm:stair", ``BiconvexInput.shifted_connected),
   ("lem:ports", ``BiconvexInput.ports_disjoint),
   ("lem:ports", ``BiconvexInput.point_bounds),
   ("lem:ports", ``BiconvexInput.padding_bounds),
   ("lem:ports", ``BiconvexInput.padding_disjoint),
   ("lem:ports", ``BiconvexInput.front_injective),
   ("lem:ports", ``BiconvexInput.padding_near),
   ("lem:ports", ``BiconvexInput.switch_difference),
   ("lem:ports", ``BiconvexInput.port_changes),
   ("lem:ports", ``BiconvexInput.untouched),
   ("lem:ports", ``BiconvexInput.port_neighbors),
   ("lem:ports", ``BiconvexInput.front_neighbors),
   ("lem:ports", ``BiconvexInput.same_remainder),
   ("lem:exchange", ``BiconvexInput.missed_change),
   ("lem:exchange", ``BiconvexInput.exchange_involutive),
   ("lem:exchange", ``BiconvexInput.exchange_hit),
   ("lem:exchange", ``BiconvexInput.exchange_bound),
   ("lem:exchange", ``BiconvexInput.exchange_row),
   ("lem:exchange", ``BiconvexInput.trail_bound),
   ("lem:exchange", ``BiconvexInput.layout_bound),
   ("thm:hidden", ``BiconvexInput.required_hit),
   ("thm:hidden", ``BiconvexInput.permutation_average),
   ("thm:hidden", ``BiconvexInput.hidden_randomized),
   ("thm:hidden", ``BiconvexInput.hidden_deterministic),
   ("thm:hidden", ``BiconvexInput.hidden_certificate),
   ("thm:hidden", ``BiconvexInput.list_cover_lower)]

elab "#verify_biconvexinput" : command => do
  let env ← getEnv
  let included : List Name := [`BiconvexInput, `BiconvexInput.Connected, `BiconvexInput.CoverDefs, `BiconvexInput.Defs, `BiconvexInput.Dense, `BiconvexInput.EndpointDefs, `BiconvexInput.EndpointOrder, `BiconvexInput.Exchange, `BiconvexInput.Graphs, `BiconvexInput.Hidden, `BiconvexInput.Lists, `BiconvexInput.Main, `BiconvexInput.Necessity, `BiconvexInput.PortDefs, `BiconvexInput.Ports, `BiconvexInput.Prefixes, `BiconvexInput.Probe, `BiconvexInput.ProbeDefs, `BiconvexInput.Queries, `BiconvexInput.Recognition, `BiconvexInput.ScanDefs, `BiconvexInput.Schedule, `BiconvexInput.Shift, `BiconvexInput.SiteDefs, `BiconvexInput.SiteGraphs, `BiconvexInput.Sites, `BiconvexInput.Solution, `BiconvexInput.Stair, `BiconvexInput.StairDefs, `BiconvexInput.Sufficiency, `BiconvexInput.Sweep, `BiconvexInput.SwitchDefs]
  let required : List Name := [`BiconvexInputChallenge.columns_iff, `BiconvexInputChallenge.shape_columns, `BiconvexInputChallenge.prefix_side, `BiconvexInputChallenge.prefix_convex, `BiconvexInputChallenge.columns_shape, `BiconvexInputChallenge.choose_anchors, `BiconvexInputChallenge.outer_end, `BiconvexInputChallenge.shape_obstruction, `BiconvexInputChallenge.endpoint_injective, `BiconvexInputChallenge.endpoint_blocks, `BiconvexInputChallenge.endpoint_shape, `BiconvexInputChallenge.endpoint_order, `BiconvexInputChallenge.endpoint_criterion, `BiconvexInputChallenge.first_available, `BiconvexInputChallenge.greedy_step, `BiconvexInputChallenge.greedy_schedule, `BiconvexInputChallenge.mark_rule, `BiconvexInputChallenge.marked_owner, `BiconvexInputChallenge.sweep_covers, `BiconvexInputChallenge.sweep_size, `BiconvexInputChallenge.schedule_bound, `BiconvexInputChallenge.compact_cover, `BiconvexInputChallenge.connected_of_hub, `BiconvexInputChallenge.connected_mono, `BiconvexInputChallenge.matching_lower_bound, `BiconvexInputChallenge.cover_unique, `BiconvexInputChallenge.coverBase_connected, `BiconvexInputChallenge.coverPlus_connected, `BiconvexInputChallenge.coverBase_chain, `BiconvexInputChallenge.coverPlus_chain, `BiconvexInputChallenge.coverBase_biconvex, `BiconvexInputChallenge.specialRank_injective, `BiconvexInputChallenge.coverPlus_biconvex, `BiconvexInputChallenge.coverBase_number, `BiconvexInputChallenge.coverPlus_number, `BiconvexInputChallenge.cover_family, `BiconvexInputChallenge.recognitionBase_biconvex, `BiconvexInputChallenge.recognitionBase_connected, `BiconvexInputChallenge.recognitionPlus_connected, `BiconvexInputChallenge.six_cycle_obstruction, `BiconvexInputChallenge.recognitionPlus_not_biconvex, `BiconvexInputChallenge.recognition_family, `BiconvexInputChallenge.approximation_gap, `BiconvexInputChallenge.transcript_stability, `BiconvexInputChallenge.eval_eq_of_unqueried, `BiconvexInputChallenge.deterministic_query_bound, `BiconvexInputChallenge.randomized_query_bound, `BiconvexInputChallenge.coverCell_injective, `BiconvexInputChallenge.recognitionCell_injective, `BiconvexInputChallenge.cover_oneChange, `BiconvexInputChallenge.recognition_oneChange, `BiconvexInputChallenge.cover_deterministic_bound, `BiconvexInputChallenge.recognition_deterministic_bound, `BiconvexInputChallenge.cover_randomized_bound, `BiconvexInputChallenge.recognition_randomized_bound, `BiconvexInputChallenge.separate_sites, `BiconvexInputChallenge.cross_conflict, `BiconvexInputChallenge.conflict_graph, `BiconvexInputChallenge.site_injective, `BiconvexInputChallenge.site_change, `BiconvexInputChallenge.sequence_deterministic, `BiconvexInputChallenge.sequence_randomized, `BiconvexInputChallenge.cover_sites, `BiconvexInputChallenge.recognition_sites, `BiconvexInputChallenge.labels_injective, `BiconvexInputChallenge.row_neighbors, `BiconvexInputChallenge.col_neighbors, `BiconvexInputChallenge.list_degrees, `BiconvexInputChallenge.twin_connected, `BiconvexInputChallenge.cycle_obstruction, `BiconvexInputChallenge.toggle_not_biconvex, `BiconvexInputChallenge.blank_biconvex, `BiconvexInputChallenge.switched_answers, `BiconvexInputChallenge.toggle_change, `BiconvexInputChallenge.list_deterministic, `BiconvexInputChallenge.list_randomized, `BiconvexInputChallenge.read_entry, `BiconvexInputChallenge.probe_cell, `BiconvexInputChallenge.probe_simulation, `BiconvexInputChallenge.sorted_list_bound, `BiconvexInputChallenge.sorted_list_randomized, `BiconvexInputChallenge.consistent_graph, `BiconvexInputChallenge.stair_order, `BiconvexInputChallenge.stair_biconvex, `BiconvexInputChallenge.stair_diagonal, `BiconvexInputChallenge.switch_rows, `BiconvexInputChallenge.shifted_biconvex, `BiconvexInputChallenge.stair_cover, `BiconvexInputChallenge.shifted_upper, `BiconvexInputChallenge.shifted_matching, `BiconvexInputChallenge.shifted_cover, `BiconvexInputChallenge.band_connected, `BiconvexInputChallenge.stair_connected, `BiconvexInputChallenge.shifted_connected, `BiconvexInputChallenge.ports_disjoint, `BiconvexInputChallenge.point_bounds, `BiconvexInputChallenge.padding_bounds, `BiconvexInputChallenge.padding_disjoint, `BiconvexInputChallenge.front_injective, `BiconvexInputChallenge.padding_near, `BiconvexInputChallenge.switch_difference, `BiconvexInputChallenge.port_changes, `BiconvexInputChallenge.untouched, `BiconvexInputChallenge.port_neighbors, `BiconvexInputChallenge.front_neighbors, `BiconvexInputChallenge.same_remainder, `BiconvexInputChallenge.missed_change, `BiconvexInputChallenge.exchange_involutive, `BiconvexInputChallenge.exchange_hit, `BiconvexInputChallenge.exchange_bound, `BiconvexInputChallenge.exchange_row, `BiconvexInputChallenge.trail_bound, `BiconvexInputChallenge.layout_bound, `BiconvexInputChallenge.required_hit, `BiconvexInputChallenge.permutation_average, `BiconvexInputChallenge.hidden_randomized, `BiconvexInputChallenge.hidden_deterministic, `BiconvexInputChallenge.hidden_certificate, `BiconvexInputChallenge.list_cover_lower]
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

#verify_biconvexinput
