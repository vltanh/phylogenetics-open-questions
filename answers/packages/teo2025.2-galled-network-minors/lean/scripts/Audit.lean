module
public meta import Lean.Elab.Command
import all GalledMinors
import all GalledMinors.Attachment
import all GalledMinors.Counts
import all GalledMinors.CutDefs
import all GalledMinors.Cuts
import all GalledMinors.CycleWidth
import all GalledMinors.Defs
import all GalledMinors.FanDefs
import all GalledMinors.FanStructure
import all GalledMinors.FanWidth
import all GalledMinors.Frames
import all GalledMinors.Local
import all GalledMinors.MinorWidth
import all GalledMinors.Minors
import all GalledMinors.MoralWidth
import all GalledMinors.Network
import all GalledMinors.Patches
import all GalledMinors.Solution
import all GalledMinors.Subtrees
import all GalledMinors.WidthDefs
import all GalledMinors.WitnessDefs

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
  [("lem:subtrees", ``GalledMinors.hit_splice),
   ("lem:subtrees", ``GalledMinors.overlap_parts),
   ("lem:subtrees", ``GalledMinors.runs_union),
   ("lem:subtrees", ``GalledMinors.runs_of_pairs),
   ("lem:subtrees", ``GalledMinors.bag_helly),
   ("thm:minor", ``GalledMinors.path_predicate),
   ("thm:minor", ``GalledMinors.connected_trace),
   ("thm:minor", ``GalledMinors.minor_bound),
   ("thm:minor", ``GalledMinors.width_attained),
   ("thm:minor", ``GalledMinors.width_min),
   ("thm:minor", ``GalledMinors.width_mono),
   ("thm:minor", ``GalledMinors.treewidth_minor),
   ("lem:patch", ``GalledMinors.occurs_patch),
   ("lem:patch", ``GalledMinors.patch_hit),
   ("lem:patch", ``GalledMinors.patch_runs),
   ("lem:patch", ``GalledMinors.patch_linked),
   ("lem:patch", ``GalledMinors.patch_ready),
   ("lem:patch", ``GalledMinors.splice_ready),
   ("lem:patch", ``GalledMinors.runs_false),
   ("lem:patch", ``GalledMinors.restricted_mem),
   ("lem:patch", ``GalledMinors.restrict_ready),
   ("lem:patch", ``GalledMinors.squeeze_mem),
   ("lem:patch", ``GalledMinors.squeeze_ready),
   ("lem:attach", ``GalledMinors.tripod_mem),
   ("lem:attach", ``GalledMinors.tripod_ready),
   ("lem:attach", ``GalledMinors.attachment_ready),
   ("lem:attach", ``GalledMinors.retrofit_ready),
   ("lem:attach", ``GalledMinors.retained_pair),
   ("lem:attach", ``GalledMinors.add_marriage),
   ("lem:cuts", ``GalledMinors.root_not_hybrid),
   ("lem:cuts", ``GalledMinors.two_parents),
   ("lem:cuts", ``GalledMinors.hybrid_child),
   ("lem:cuts", ``GalledMinors.binary_bicombining),
   ("lem:cuts", ``GalledMinors.outside_parent),
   ("lem:cuts", ``GalledMinors.mismatch_hybrid),
   ("lem:cuts", ``GalledMinors.tree_edge_side),
   ("lem:cuts", ``GalledMinors.tree_walk_side),
   ("lem:cuts", ``GalledMinors.galled_cuts),
   ("lem:cuts", ``GalledMinors.root_path_outside),
   ("lem:cuts", ``GalledMinors.touches_inside),
   ("lem:cuts", ``GalledMinors.mismatch_blob),
   ("lem:cuts", ``GalledMinors.blob_cuts),
   ("lem:cuts", ``GalledMinors.child_cut),
   ("lem:cuts", ``GalledMinors.path_uses_child),
   ("lem:cuts", ``GalledMinors.blob_criterion),
   ("lem:cycle", ``GalledMinors.parent_route),
   ("lem:cycle", ``GalledMinors.first_contact),
   ("lem:cycle", ``GalledMinors.cycle_bag),
   ("lem:cycle", ``GalledMinors.hybrid_width),
   ("thm:equality", ``GalledMinors.moral_contains),
   ("thm:equality", ``GalledMinors.marriage_cases),
   ("thm:equality", ``GalledMinors.step_width),
   ("thm:equality", ``GalledMinors.partial_width),
   ("thm:equality", ``GalledMinors.moral_width),
   ("thm:equality", ``GalledMinors.exact_treewidth),
   ("thm:equality", ``GalledMinors.blob_treewidth),
   ("thm:equality", ``GalledMinors.galled_treewidth),
   ("lem:family", ``GalledMinors.slots_pos),
   ("lem:family", ``GalledMinors.serial_val),
   ("lem:family", ``GalledMinors.target_left),
   ("lem:family", ``GalledMinors.target_right),
   ("lem:family", ``GalledMinors.left_ne_right),
   ("lem:family", ``GalledMinors.target_fibre),
   ("lem:family", ``GalledMinors.arc_to_port),
   ("lem:family", ``GalledMinors.arc_to_bud),
   ("lem:family", ``GalledMinors.arc_to_hybrid),
   ("lem:family", ``GalledMinors.arc_to_tip),
   ("lem:family", ``GalledMinors.arc_from_port),
   ("lem:family", ``GalledMinors.arc_from_hybrid),
   ("lem:family", ``GalledMinors.bud_leaf),
   ("lem:family", ``GalledMinors.tip_leaf),
   ("lem:family", ``GalledMinors.tail_leaf),
   ("lem:family", ``GalledMinors.atMostOne_not_two),
   ("lem:family", ``GalledMinors.not_hybrid_spine),
   ("lem:family", ``GalledMinors.not_hybrid_port),
   ("lem:family", ``GalledMinors.not_hybrid_bud),
   ("lem:family", ``GalledMinors.not_hybrid_tip),
   ("lem:family", ``GalledMinors.not_hybrid_tail),
   ("lem:family", ``GalledMinors.is_hybrid),
   ("lem:family", ``GalledMinors.hybrid_iff),
   ("lem:family", ``GalledMinors.one_parent_port),
   ("lem:family", ``GalledMinors.one_parent_bud),
   ("lem:family", ``GalledMinors.one_parent_tip),
   ("lem:family", ``GalledMinors.one_parent_spine),
   ("lem:family", ``GalledMinors.one_parent_tail),
   ("lem:family", ``GalledMinors.port_two_children),
   ("lem:family", ``GalledMinors.hybrid_one_child),
   ("lem:family", ``GalledMinors.spine_two_children),
   ("lem:family", ``GalledMinors.rank_increases),
   ("lem:family", ``GalledMinors.acyclic),
   ("lem:family", ``GalledMinors.root_no_parent),
   ("lem:family", ``GalledMinors.nonroot_parent),
   ("lem:family", ``GalledMinors.all_reachable),
   ("lem:family", ``GalledMinors.binary_network),
   ("lem:family", ``GalledMinors.tree_child),
   ("lem:family", ``GalledMinors.time_respects_arcs),
   ("lem:family", ``GalledMinors.temporal),
   ("lem:family", ``GalledMinors.common_leaf_time),
   ("lem:family", ``GalledMinors.contemporaneous_temporal),
   ("lem:family", ``GalledMinors.hybrid_children_are_leaves),
   ("lem:family", ``GalledMinors.no_hybrid_ancestor),
   ("lem:family", ``GalledMinors.spine_chain),
   ("lem:family", ``GalledMinors.reverse_reach),
   ("lem:family", ``GalledMinors.treeEdgeAvoid_symm),
   ("lem:family", ``GalledMinors.root_to_port_tree_edges),
   ("lem:family", ``GalledMinors.galled),
   ("lem:family", ``GalledMinors.vertex_count),
   ("lem:family", ``GalledMinors.hybrid_count),
   ("lem:family", ``GalledMinors.leaf_count),
   ("lem:certificate", ``GalledMinors.firstSpine_val),
   ("lem:certificate", ``GalledMinors.branch_spine_iff),
   ("lem:certificate", ``GalledMinors.firstSpine_mem),
   ("lem:certificate", ``GalledMinors.serial_spine_mem),
   ("lem:certificate", ``GalledMinors.from_first_spine),
   ("lem:certificate", ``GalledMinors.from_first_to_port),
   ("lem:certificate", ``GalledMinors.from_first_to_member),
   ("lem:certificate", ``GalledMinors.branch_connected),
   ("lem:certificate", ``GalledMinors.branches_disjoint),
   ("lem:certificate", ``GalledMinors.branches_touch),
   ("lem:certificate", ``GalledMinors.moral_of_undirected),
   ("lem:certificate", ``GalledMinors.arbitrary_clique_minors),
   ("thm:gap", ``GalledMinors.witness_width),
   ("thm:gap", ``GalledMinors.unbounded),
   ("lem:fan", ``GalledMinors.fan_bud),
   ("lem:fan", ``GalledMinors.fan_root),
   ("lem:fan", ``GalledMinors.fan_arm),
   ("lem:fan", ``GalledMinors.fan_hybrid),
   ("lem:fan", ``GalledMinors.fan_parent_count),
   ("lem:fan", ``GalledMinors.fan_multiple),
   ("lem:fan", ``GalledMinors.fan_children),
   ("lem:fan", ``GalledMinors.fan_rank),
   ("lem:fan", ``GalledMinors.fan_structure),
   ("lem:frame", ``GalledMinors.append_ready),
   ("lem:frame", ``GalledMinors.arm_bags),
   ("lem:frame", ``GalledMinors.fan_underlying_frame),
   ("lem:frame", ``GalledMinors.fan_moral_frame),
   ("lem:frame", ``GalledMinors.fan_support),
   ("lem:frame", ``GalledMinors.fan_extend),
   ("thm:fan", ``GalledMinors.frame_width),
   ("thm:fan", ``GalledMinors.fan_upper),
   ("thm:fan", ``GalledMinors.fan_lower),
   ("thm:fan", ``GalledMinors.fan_widths)]

elab "#verify_galledminors" : command => do
  let env ← getEnv
  let included : List Name := [`GalledMinors, `GalledMinors.Attachment, `GalledMinors.Counts, `GalledMinors.CutDefs, `GalledMinors.Cuts, `GalledMinors.CycleWidth, `GalledMinors.Defs, `GalledMinors.FanDefs, `GalledMinors.FanStructure, `GalledMinors.FanWidth, `GalledMinors.Frames, `GalledMinors.Local, `GalledMinors.MinorWidth, `GalledMinors.Minors, `GalledMinors.MoralWidth, `GalledMinors.Network, `GalledMinors.Patches, `GalledMinors.Solution, `GalledMinors.Subtrees, `GalledMinors.WidthDefs, `GalledMinors.WitnessDefs]
  let required : List Name := [`GalledMinorsChallenge.hit_splice, `GalledMinorsChallenge.overlap_parts, `GalledMinorsChallenge.runs_union, `GalledMinorsChallenge.runs_of_pairs, `GalledMinorsChallenge.bag_helly, `GalledMinorsChallenge.path_predicate, `GalledMinorsChallenge.connected_trace, `GalledMinorsChallenge.minor_bound, `GalledMinorsChallenge.width_attained, `GalledMinorsChallenge.width_min, `GalledMinorsChallenge.width_mono, `GalledMinorsChallenge.treewidth_minor, `GalledMinorsChallenge.occurs_patch, `GalledMinorsChallenge.patch_hit, `GalledMinorsChallenge.patch_runs, `GalledMinorsChallenge.patch_linked, `GalledMinorsChallenge.patch_ready, `GalledMinorsChallenge.splice_ready, `GalledMinorsChallenge.runs_false, `GalledMinorsChallenge.restricted_mem, `GalledMinorsChallenge.restrict_ready, `GalledMinorsChallenge.squeeze_mem, `GalledMinorsChallenge.squeeze_ready, `GalledMinorsChallenge.tripod_mem, `GalledMinorsChallenge.tripod_ready, `GalledMinorsChallenge.attachment_ready, `GalledMinorsChallenge.retrofit_ready, `GalledMinorsChallenge.retained_pair, `GalledMinorsChallenge.add_marriage, `GalledMinorsChallenge.root_not_hybrid, `GalledMinorsChallenge.two_parents, `GalledMinorsChallenge.hybrid_child, `GalledMinorsChallenge.binary_bicombining, `GalledMinorsChallenge.outside_parent, `GalledMinorsChallenge.mismatch_hybrid, `GalledMinorsChallenge.tree_edge_side, `GalledMinorsChallenge.tree_walk_side, `GalledMinorsChallenge.galled_cuts, `GalledMinorsChallenge.root_path_outside, `GalledMinorsChallenge.touches_inside, `GalledMinorsChallenge.mismatch_blob, `GalledMinorsChallenge.blob_cuts, `GalledMinorsChallenge.child_cut, `GalledMinorsChallenge.path_uses_child, `GalledMinorsChallenge.blob_criterion, `GalledMinorsChallenge.parent_route, `GalledMinorsChallenge.first_contact, `GalledMinorsChallenge.cycle_bag, `GalledMinorsChallenge.hybrid_width, `GalledMinorsChallenge.moral_contains, `GalledMinorsChallenge.marriage_cases, `GalledMinorsChallenge.step_width, `GalledMinorsChallenge.partial_width, `GalledMinorsChallenge.moral_width, `GalledMinorsChallenge.exact_treewidth, `GalledMinorsChallenge.blob_treewidth, `GalledMinorsChallenge.galled_treewidth, `GalledMinorsChallenge.slots_pos, `GalledMinorsChallenge.serial_val, `GalledMinorsChallenge.target_left, `GalledMinorsChallenge.target_right, `GalledMinorsChallenge.left_ne_right, `GalledMinorsChallenge.target_fibre, `GalledMinorsChallenge.arc_to_port, `GalledMinorsChallenge.arc_to_bud, `GalledMinorsChallenge.arc_to_hybrid, `GalledMinorsChallenge.arc_to_tip, `GalledMinorsChallenge.arc_from_port, `GalledMinorsChallenge.arc_from_hybrid, `GalledMinorsChallenge.bud_leaf, `GalledMinorsChallenge.tip_leaf, `GalledMinorsChallenge.tail_leaf, `GalledMinorsChallenge.atMostOne_not_two, `GalledMinorsChallenge.not_hybrid_spine, `GalledMinorsChallenge.not_hybrid_port, `GalledMinorsChallenge.not_hybrid_bud, `GalledMinorsChallenge.not_hybrid_tip, `GalledMinorsChallenge.not_hybrid_tail, `GalledMinorsChallenge.is_hybrid, `GalledMinorsChallenge.hybrid_iff, `GalledMinorsChallenge.one_parent_port, `GalledMinorsChallenge.one_parent_bud, `GalledMinorsChallenge.one_parent_tip, `GalledMinorsChallenge.one_parent_spine, `GalledMinorsChallenge.one_parent_tail, `GalledMinorsChallenge.port_two_children, `GalledMinorsChallenge.hybrid_one_child, `GalledMinorsChallenge.spine_two_children, `GalledMinorsChallenge.rank_increases, `GalledMinorsChallenge.acyclic, `GalledMinorsChallenge.root_no_parent, `GalledMinorsChallenge.nonroot_parent, `GalledMinorsChallenge.all_reachable, `GalledMinorsChallenge.binary_network, `GalledMinorsChallenge.tree_child, `GalledMinorsChallenge.time_respects_arcs, `GalledMinorsChallenge.temporal, `GalledMinorsChallenge.common_leaf_time, `GalledMinorsChallenge.contemporaneous_temporal, `GalledMinorsChallenge.hybrid_children_are_leaves, `GalledMinorsChallenge.no_hybrid_ancestor, `GalledMinorsChallenge.spine_chain, `GalledMinorsChallenge.reverse_reach, `GalledMinorsChallenge.treeEdgeAvoid_symm, `GalledMinorsChallenge.root_to_port_tree_edges, `GalledMinorsChallenge.galled, `GalledMinorsChallenge.vertex_count, `GalledMinorsChallenge.hybrid_count, `GalledMinorsChallenge.leaf_count, `GalledMinorsChallenge.firstSpine_val, `GalledMinorsChallenge.branch_spine_iff, `GalledMinorsChallenge.firstSpine_mem, `GalledMinorsChallenge.serial_spine_mem, `GalledMinorsChallenge.from_first_spine, `GalledMinorsChallenge.from_first_to_port, `GalledMinorsChallenge.from_first_to_member, `GalledMinorsChallenge.branch_connected, `GalledMinorsChallenge.branches_disjoint, `GalledMinorsChallenge.branches_touch, `GalledMinorsChallenge.moral_of_undirected, `GalledMinorsChallenge.arbitrary_clique_minors, `GalledMinorsChallenge.witness_width, `GalledMinorsChallenge.unbounded, `GalledMinorsChallenge.fan_bud, `GalledMinorsChallenge.fan_root, `GalledMinorsChallenge.fan_arm, `GalledMinorsChallenge.fan_hybrid, `GalledMinorsChallenge.fan_parent_count, `GalledMinorsChallenge.fan_multiple, `GalledMinorsChallenge.fan_children, `GalledMinorsChallenge.fan_rank, `GalledMinorsChallenge.fan_structure, `GalledMinorsChallenge.append_ready, `GalledMinorsChallenge.arm_bags, `GalledMinorsChallenge.fan_underlying_frame, `GalledMinorsChallenge.fan_moral_frame, `GalledMinorsChallenge.fan_support, `GalledMinorsChallenge.fan_extend, `GalledMinorsChallenge.frame_width, `GalledMinorsChallenge.fan_upper, `GalledMinorsChallenge.fan_lower, `GalledMinorsChallenge.fan_widths]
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

#verify_galledminors
