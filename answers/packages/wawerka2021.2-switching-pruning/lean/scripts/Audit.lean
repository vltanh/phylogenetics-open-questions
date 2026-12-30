module
public meta import Lean.Elab.Command
import all SwitchingPruning
import all SwitchingPruning.Allowed
import all SwitchingPruning.Avoidance
import all SwitchingPruning.Bellman
import all SwitchingPruning.Bounds
import all SwitchingPruning.Branch
import all SwitchingPruning.BranchDefs
import all SwitchingPruning.Certificate
import all SwitchingPruning.DPDefs
import all SwitchingPruning.Defs
import all SwitchingPruning.Detection
import all SwitchingPruning.Embedding
import all SwitchingPruning.Main
import all SwitchingPruning.Network
import all SwitchingPruning.Reduction
import all SwitchingPruning.Result
import all SwitchingPruning.Route
import all SwitchingPruning.ScenarioDefs
import all SwitchingPruning.Solution
import all SwitchingPruning.SpanResult
import all SwitchingPruning.Subdivision
import all SwitchingPruning.Table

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
  [("lem:walk", ``SwitchingPruning.Walk.trans),
   ("lem:walk", ``SwitchingPruning.Walk.mono),
   ("lem:walk", ``SwitchingPruning.Walk.last),
   ("lem:walk", ``SwitchingPruning.Walk.avoid),
   ("lem:walk", ``SwitchingPruning.switching_arc_subgraph),
   ("lem:walk", ``SwitchingPruning.switching_root_walk),
   ("thm:avoid", ``SwitchingPruning.reachable_predecessor),
   ("thm:avoid", ``SwitchingPruning.reachable_implies_prunable),
   ("thm:avoid", ``SwitchingPruning.prunable_implies_reachable),
   ("thm:avoid", ``SwitchingPruning.simultaneous_pruning_iff),
   ("thm:avoid", ``SwitchingPruning.unavoidable_vertex_iff),
   ("lem:allowed", ``SwitchingPruning.walk_order),
   ("lem:allowed", ``SwitchingPruning.arc_nonroot),
   ("lem:allowed", ``SwitchingPruning.respecting_switching),
   ("lem:allowed", ``SwitchingPruning.respecting_active),
   ("lem:allowed", ``SwitchingPruning.active_implies_reaches),
   ("lem:allowed", ``SwitchingPruning.allowed_iff),
   ("lem:allowed", ``SwitchingPruning.active_extension),
   ("lem:allowed", ``SwitchingPruning.active_possible),
   ("thm:branch", ``SwitchingPruning.keep_iff),
   ("thm:branch", ``SwitchingPruning.keep_prefix),
   ("thm:branch", ``SwitchingPruning.keep_suffix),
   ("thm:branch", ``SwitchingPruning.unary_iff),
   ("thm:branch", ``SwitchingPruning.flag_le_charge),
   ("thm:branch", ``SwitchingPruning.flag_sharp),
   ("thm:branch", ``SwitchingPruning.retained_on_arc),
   ("thm:branch", ``SwitchingPruning.reaches_taxon),
   ("thm:branch", ``SwitchingPruning.removal_iff),
   ("lem:sibling", ``SwitchingPruning.sibling_flag),
   ("lem:sibling", ``SwitchingPruning.tree_child_live),
   ("lem:sibling", ``SwitchingPruning.sibling_visibility),
   ("lem:lca", ``SwitchingPruning.route_walk),
   ("lem:lca", ``SwitchingPruning.route_mono),
   ("lem:lca", ``SwitchingPruning.route_of_walk),
   ("lem:lca", ``SwitchingPruning.selected_order),
   ("lem:lca", ``SwitchingPruning.selected_no_return),
   ("lem:lca", ``SwitchingPruning.compare_ancestors),
   ("lem:lca", ``SwitchingPruning.first_match),
   ("lem:lca", ``SwitchingPruning.selected_unique),
   ("lem:lca", ``SwitchingPruning.split_iff_lca),
   ("lem:lca", ``SwitchingPruning.split_exists),
   ("lem:trace", ``SwitchingPruning.trace_exists),
   ("lem:trace", ``SwitchingPruning.trace_unique),
   ("lem:trace", ``SwitchingPruning.trace_mono),
   ("lem:trace", ``SwitchingPruning.route_live),
   ("lem:trace", ``SwitchingPruning.trace_retained),
   ("lem:length", ``SwitchingPruning.transit_compressed),
   ("lem:length", ``SwitchingPruning.fee_compressed),
   ("lem:length", ``SwitchingPruning.display_cost),
   ("thm:comparison", ``SwitchingPruning.transit_comparison),
   ("thm:comparison", ``SwitchingPruning.fee_comparison),
   ("thm:comparison", ``SwitchingPruning.cost_comparison),
   ("thm:comparison", ``SwitchingPruning.switching_bound),
   ("thm:certificate", ``SwitchingPruning.route_used),
   ("thm:certificate", ``SwitchingPruning.trace_used),
   ("thm:certificate", ``SwitchingPruning.forced_route),
   ("thm:certificate", ``SwitchingPruning.forced_trace),
   ("thm:certificate", ``SwitchingPruning.exact_certificate),
   ("lem:bellman", ``SwitchingPruning.optimum_attained),
   ("lem:bellman", ``SwitchingPruning.optimum_le),
   ("lem:bellman", ``SwitchingPruning.finite_min),
   ("lem:bellman", ``SwitchingPruning.tip_value),
   ("lem:bellman", ``SwitchingPruning.transit_step),
   ("lem:bellman", ``SwitchingPruning.advance_sound),
   ("lem:bellman", ``SwitchingPruning.advance_complete),
   ("lem:bellman", ``SwitchingPruning.fork_step),
   ("lem:table", ``SwitchingPruning.sweep_spec),
   ("lem:table", ``SwitchingPruning.cache_spec),
   ("lem:table", ``SwitchingPruning.row_spec),
   ("lem:table", ``SwitchingPruning.table_spec),
   ("lem:table", ``SwitchingPruning.value_spec),
   ("lem:detection", ``SwitchingPruning.reachable_correct),
   ("lem:detection", ``SwitchingPruning.single_child_correct),
   ("lem:detection", ``SwitchingPruning.charges_correct),
   ("thm:lower", ``SwitchingPruning.transit_agrees),
   ("thm:lower", ``SwitchingPruning.fee_agrees),
   ("thm:lower", ``SwitchingPruning.cost_agrees),
   ("thm:lower", ``SwitchingPruning.run_spec),
   ("thm:lower", ``SwitchingPruning.lower_bound),
   ("thm:lower", ``SwitchingPruning.tight_iff),
   ("thm:lower", ``SwitchingPruning.inside_used),
   ("thm:lower", ``SwitchingPruning.accept_spec),
   ("thm:lower", ``SwitchingPruning.certify_spec),
   ("lem:subdivision", ``SwitchingPruning.supported_walk),
   ("lem:subdivision", ``SwitchingPruning.active_span),
   ("lem:subdivision", ``SwitchingPruning.select_span),
   ("lem:subdivision", ``SwitchingPruning.extra_above),
   ("lem:subdivision", ``SwitchingPruning.span_switching),
   ("thm:span", ``SwitchingPruning.span_trace),
   ("thm:span", ``SwitchingPruning.span_bound),
   ("lem:network", ``SwitchingPruning.endpointSlot_spec),
   ("lem:network", ``SwitchingPruning.port_arc),
   ("lem:network", ``SwitchingPruning.incidenceParent_arc),
   ("lem:network", ``SwitchingPruning.vertexTag_portParent),
   ("lem:network", ``SwitchingPruning.vertexTag_incidenceParent),
   ("lem:network", ``SwitchingPruning.incidenceParents_ne),
   ("lem:network", ``SwitchingPruning.portParent_eq_incidenceParent),
   ("lem:network", ``SwitchingPruning.arc_retic_ports),
   ("lem:network", ``SwitchingPruning.arc_retic_iff),
   ("lem:network", ``SwitchingPruning.no_arc_to_root),
   ("lem:network", ``SwitchingPruning.arc_mark_parent),
   ("lem:network", ``SwitchingPruning.arc_branch_parent),
   ("lem:network", ``SwitchingPruning.arc_leaf_parent),
   ("lem:network", ``SwitchingPruning.arc_spine_parent),
   ("lem:network", ``SwitchingPruning.spine_outdegree),
   ("lem:network", ``SwitchingPruning.constructed_binary),
   ("lem:network", ``SwitchingPruning.arc_increases),
   ("lem:network", ``SwitchingPruning.incoming_unique_nonretic),
   ("lem:network", ``SwitchingPruning.reticulation_leaf_child),
   ("lem:network", ``SwitchingPruning.reticulation_visible),
   ("lem:switch", ``SwitchingPruning.tag_portParent),
   ("lem:switch", ``SwitchingPruning.tag_incidenceParent),
   ("lem:switch", ``SwitchingPruning.selected_retic_iff),
   ("lem:switch", ``SwitchingPruning.selected_nonretic_iff),
   ("lem:switch", ``SwitchingPruning.selected_is_switching),
   ("lem:switch", ``SwitchingPruning.all_switchings),
   ("lem:switch", ``SwitchingPruning.switching_root_connected),
   ("lem:switch", ``SwitchingPruning.constructed_root_connected),
   ("thm:independent", ``SwitchingPruning.selected_preserves_tag),
   ("thm:independent", ``SwitchingPruning.walk_preserves_tag),
   ("thm:independent", ``SwitchingPruning.owner_incident),
   ("thm:independent", ``SwitchingPruning.mark_reaches_leaf),
   ("thm:independent", ``SwitchingPruning.mark_live_iff),
   ("thm:independent", ``SwitchingPruning.survivors_eq_used),
   ("thm:independent", ``SwitchingPruning.survivors_cover),
   ("thm:independent", ``SwitchingPruning.cover_lifts),
   ("thm:independent", ``SwitchingPruning.pruned_independent),
   ("thm:independent", ``SwitchingPruning.complement_cover),
   ("thm:independent", ``SwitchingPruning.independent_lifts),
   ("thm:independent", ``SwitchingPruning.prunes_marked_iff),
   ("thm:independent", ``SwitchingPruning.marked_joint_pruning_iff),
   ("thm:independent", ``SwitchingPruning.each_mark_prunable),
   ("thm:independent", ``SwitchingPruning.adjacent_marks_not_jointly_prunable),
   ("thm:weighted", ``SwitchingPruning.weight_mono),
   ("thm:weighted", ``SwitchingPruning.weight_unit),
   ("thm:weighted", ``SwitchingPruning.survival_budget_iff),
   ("thm:weighted", ``SwitchingPruning.pruning_budget_iff),
   ("thm:weighted", ``SwitchingPruning.minimum_survival_eq_cover),
   ("thm:weighted", ``SwitchingPruning.maximum_pruning_eq_independent),
   ("thm:weighted", ``SwitchingPruning.survival_ratio_transfer),
   ("thm:weighted", ``SwitchingPruning.pruning_ratio_transfer)]

elab "#verify_switchingpruning" : command => do
  let env ← getEnv
  let included : List Name := [`SwitchingPruning,
    `SwitchingPruning.Allowed,
    `SwitchingPruning.Avoidance,
    `SwitchingPruning.Bellman,
    `SwitchingPruning.Bounds,
    `SwitchingPruning.Branch,
    `SwitchingPruning.BranchDefs,
    `SwitchingPruning.Certificate,
    `SwitchingPruning.DPDefs,
    `SwitchingPruning.Defs,
    `SwitchingPruning.Detection,
    `SwitchingPruning.Embedding,
    `SwitchingPruning.Main,
    `SwitchingPruning.Network,
    `SwitchingPruning.Reduction,
    `SwitchingPruning.Result,
    `SwitchingPruning.Route,
    `SwitchingPruning.ScenarioDefs,
    `SwitchingPruning.Solution,
    `SwitchingPruning.SpanResult,
    `SwitchingPruning.Subdivision,
    `SwitchingPruning.Table]
  let required : List Name := [`SwitchingPruningChallenge.Walk_trans,
    `SwitchingPruningChallenge.Walk_mono,
    `SwitchingPruningChallenge.Walk_last,
    `SwitchingPruningChallenge.Walk_avoid,
    `SwitchingPruningChallenge.switching_arc_subgraph,
    `SwitchingPruningChallenge.switching_root_walk,
    `SwitchingPruningChallenge.reachable_predecessor,
    `SwitchingPruningChallenge.reachable_implies_prunable,
    `SwitchingPruningChallenge.prunable_implies_reachable,
    `SwitchingPruningChallenge.simultaneous_pruning_iff,
    `SwitchingPruningChallenge.unavoidable_vertex_iff,
    `SwitchingPruningChallenge.walk_order,
    `SwitchingPruningChallenge.arc_nonroot,
    `SwitchingPruningChallenge.respecting_switching,
    `SwitchingPruningChallenge.respecting_active,
    `SwitchingPruningChallenge.active_implies_reaches,
    `SwitchingPruningChallenge.allowed_iff,
    `SwitchingPruningChallenge.active_extension,
    `SwitchingPruningChallenge.active_possible,
    `SwitchingPruningChallenge.keep_iff,
    `SwitchingPruningChallenge.keep_prefix,
    `SwitchingPruningChallenge.keep_suffix,
    `SwitchingPruningChallenge.unary_iff,
    `SwitchingPruningChallenge.flag_le_charge,
    `SwitchingPruningChallenge.flag_sharp,
    `SwitchingPruningChallenge.retained_on_arc,
    `SwitchingPruningChallenge.reaches_taxon,
    `SwitchingPruningChallenge.removal_iff,
    `SwitchingPruningChallenge.sibling_flag,
    `SwitchingPruningChallenge.tree_child_live,
    `SwitchingPruningChallenge.sibling_visibility,
    `SwitchingPruningChallenge.route_walk,
    `SwitchingPruningChallenge.route_mono,
    `SwitchingPruningChallenge.route_of_walk,
    `SwitchingPruningChallenge.selected_order,
    `SwitchingPruningChallenge.selected_no_return,
    `SwitchingPruningChallenge.compare_ancestors,
    `SwitchingPruningChallenge.first_match,
    `SwitchingPruningChallenge.selected_unique,
    `SwitchingPruningChallenge.split_iff_lca,
    `SwitchingPruningChallenge.split_exists,
    `SwitchingPruningChallenge.trace_exists,
    `SwitchingPruningChallenge.trace_unique,
    `SwitchingPruningChallenge.trace_mono,
    `SwitchingPruningChallenge.route_live,
    `SwitchingPruningChallenge.trace_retained,
    `SwitchingPruningChallenge.transit_compressed,
    `SwitchingPruningChallenge.fee_compressed,
    `SwitchingPruningChallenge.display_cost,
    `SwitchingPruningChallenge.transit_comparison,
    `SwitchingPruningChallenge.fee_comparison,
    `SwitchingPruningChallenge.cost_comparison,
    `SwitchingPruningChallenge.switching_bound,
    `SwitchingPruningChallenge.route_used,
    `SwitchingPruningChallenge.trace_used,
    `SwitchingPruningChallenge.forced_route,
    `SwitchingPruningChallenge.forced_trace,
    `SwitchingPruningChallenge.exact_certificate,
    `SwitchingPruningChallenge.optimum_attained,
    `SwitchingPruningChallenge.optimum_le,
    `SwitchingPruningChallenge.finite_min,
    `SwitchingPruningChallenge.tip_value,
    `SwitchingPruningChallenge.transit_step,
    `SwitchingPruningChallenge.advance_sound,
    `SwitchingPruningChallenge.advance_complete,
    `SwitchingPruningChallenge.fork_step,
    `SwitchingPruningChallenge.sweep_spec,
    `SwitchingPruningChallenge.cache_spec,
    `SwitchingPruningChallenge.row_spec,
    `SwitchingPruningChallenge.table_spec,
    `SwitchingPruningChallenge.value_spec,
    `SwitchingPruningChallenge.reachable_correct,
    `SwitchingPruningChallenge.single_child_correct,
    `SwitchingPruningChallenge.charges_correct,
    `SwitchingPruningChallenge.transit_agrees,
    `SwitchingPruningChallenge.fee_agrees,
    `SwitchingPruningChallenge.cost_agrees,
    `SwitchingPruningChallenge.run_spec,
    `SwitchingPruningChallenge.lower_bound,
    `SwitchingPruningChallenge.tight_iff,
    `SwitchingPruningChallenge.inside_used,
    `SwitchingPruningChallenge.accept_spec,
    `SwitchingPruningChallenge.certify_spec,
    `SwitchingPruningChallenge.supported_walk,
    `SwitchingPruningChallenge.active_span,
    `SwitchingPruningChallenge.select_span,
    `SwitchingPruningChallenge.extra_above,
    `SwitchingPruningChallenge.span_switching,
    `SwitchingPruningChallenge.span_trace,
    `SwitchingPruningChallenge.span_bound,
    `SwitchingPruningChallenge.endpointSlot_spec,
    `SwitchingPruningChallenge.port_arc,
    `SwitchingPruningChallenge.incidenceParent_arc,
    `SwitchingPruningChallenge.vertexTag_portParent,
    `SwitchingPruningChallenge.vertexTag_incidenceParent,
    `SwitchingPruningChallenge.incidenceParents_ne,
    `SwitchingPruningChallenge.portParent_eq_incidenceParent,
    `SwitchingPruningChallenge.arc_retic_ports,
    `SwitchingPruningChallenge.arc_retic_iff,
    `SwitchingPruningChallenge.no_arc_to_root,
    `SwitchingPruningChallenge.arc_mark_parent,
    `SwitchingPruningChallenge.arc_branch_parent,
    `SwitchingPruningChallenge.arc_leaf_parent,
    `SwitchingPruningChallenge.arc_spine_parent,
    `SwitchingPruningChallenge.spine_outdegree,
    `SwitchingPruningChallenge.constructed_binary,
    `SwitchingPruningChallenge.arc_increases,
    `SwitchingPruningChallenge.incoming_unique_nonretic,
    `SwitchingPruningChallenge.reticulation_leaf_child,
    `SwitchingPruningChallenge.reticulation_visible,
    `SwitchingPruningChallenge.tag_portParent,
    `SwitchingPruningChallenge.tag_incidenceParent,
    `SwitchingPruningChallenge.selected_retic_iff,
    `SwitchingPruningChallenge.selected_nonretic_iff,
    `SwitchingPruningChallenge.selected_is_switching,
    `SwitchingPruningChallenge.all_switchings,
    `SwitchingPruningChallenge.switching_root_connected,
    `SwitchingPruningChallenge.constructed_root_connected,
    `SwitchingPruningChallenge.selected_preserves_tag,
    `SwitchingPruningChallenge.walk_preserves_tag,
    `SwitchingPruningChallenge.owner_incident,
    `SwitchingPruningChallenge.mark_reaches_leaf,
    `SwitchingPruningChallenge.mark_live_iff,
    `SwitchingPruningChallenge.survivors_eq_used,
    `SwitchingPruningChallenge.survivors_cover,
    `SwitchingPruningChallenge.cover_lifts,
    `SwitchingPruningChallenge.pruned_independent,
    `SwitchingPruningChallenge.complement_cover,
    `SwitchingPruningChallenge.independent_lifts,
    `SwitchingPruningChallenge.prunes_marked_iff,
    `SwitchingPruningChallenge.marked_joint_pruning_iff,
    `SwitchingPruningChallenge.each_mark_prunable,
    `SwitchingPruningChallenge.adjacent_marks_not_jointly_prunable,
    `SwitchingPruningChallenge.weight_mono,
    `SwitchingPruningChallenge.weight_unit,
    `SwitchingPruningChallenge.survival_budget_iff,
    `SwitchingPruningChallenge.pruning_budget_iff,
    `SwitchingPruningChallenge.minimum_survival_eq_cover,
    `SwitchingPruningChallenge.maximum_pruning_eq_independent,
    `SwitchingPruningChallenge.survival_ratio_transfer,
    `SwitchingPruningChallenge.pruning_ratio_transfer]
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

#verify_switchingpruning
