module
public meta import Lean.Elab.Command
import all MarkedSplits
import all MarkedSplits.Augment
import all MarkedSplits.Branch
import all MarkedSplits.ChainModel
import all MarkedSplits.Chains
import all MarkedSplits.Closure
import all MarkedSplits.Copies
import all MarkedSplits.CopyShape
import all MarkedSplits.Crossing
import all MarkedSplits.Cuts
import all MarkedSplits.Defs
import all MarkedSplits.Encode
import all MarkedSplits.Hull
import all MarkedSplits.Insert
import all MarkedSplits.Laminar
import all MarkedSplits.Lifts
import all MarkedSplits.Mark
import all MarkedSplits.Marker
import all MarkedSplits.Model
import all MarkedSplits.OrderBounds
import all MarkedSplits.Ordering
import all MarkedSplits.Paths
import all MarkedSplits.Ports
import all MarkedSplits.Profile
import all MarkedSplits.Pruning
import all MarkedSplits.Rank
import all MarkedSplits.Reduction
import all MarkedSplits.Restriction
import all MarkedSplits.Schedules
import all MarkedSplits.Solution
import all MarkedSplits.Step
import all MarkedSplits.Switch
import all MarkedSplits.Visibility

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
  [("lem:insertion", ``MarkedSplits.marker_size),
   ("lem:insertion", ``MarkedSplits.marker_rank),
   ("lem:insertion", ``MarkedSplits.marker_acyclic),
   ("lem:insertion", ``MarkedSplits.split_arc_preserves_path),
   ("lem:insertion", ``MarkedSplits.old_path_in_marked_image),
   ("lem:insertion", ``MarkedSplits.new_marker_reachable),
   ("lem:insertion", ``MarkedSplits.colour_branches_at_marker),
   ("lem:insertion", ``MarkedSplits.colour_branches_at_original_split),
   ("lem:rank", ``MarkedSplits.rank_indegree_excess),
   ("lem:rank", ``MarkedSplits.reticulations_bounded_by_rank),
   ("lem:cuts", ``MarkedSplits.contracted_tree_edge_bound),
   ("lem:cuts", ``MarkedSplits.forest_cut_budget),
   ("lem:orders", ``MarkedSplits.width_enumeration_bound),
   ("lem:orders", ``MarkedSplits.available_order_enumerated),
   ("lem:orders", ``MarkedSplits.width_bounds_frontier),
   ("lem:hull", ``MarkedSplits.shared_arc_excludes_hidden),
   ("lem:rank", ``MarkedSplits.missing_forks_bound),
   ("lem:rank", ``MarkedSplits.hidden_bound),
   ("lem:rank", ``MarkedSplits.hidden_cap),
   ("lem:rank", ``MarkedSplits.serial_bound),
   ("lem:trees", ``MarkedSplits.fork_count),
   ("lem:trees", ``MarkedSplits.fork_injective),
   ("lem:trees", ``MarkedSplits.compact.good),
   ("lem:hull", ``MarkedSplits.hidden_off_hull),
   ("lem:hull", ``MarkedSplits.outside_hull),
   ("lem:hull", ``MarkedSplits.deletion_bound),
   ("lem:project", ``MarkedSplits.cut_characterization),
   ("lem:project", ``MarkedSplits.projection_bound),
   ("lem:project", ``MarkedSplits.candidates_bound),
   ("lem:project", ``MarkedSplits.recover_forest),
   ("lem:project", ``MarkedSplits.augmented_complete),
   ("lem:project", ``MarkedSplits.augmented_forest_list),
   ("lem:extension", ``MarkedSplits.image_extension),
   ("lem:extension", ``MarkedSplits.lift_spanning),
   ("lem:extension", ``MarkedSplits.old_clades),
   ("lem:extension", ``MarkedSplits.insert_forest),
   ("lem:extension", ``MarkedSplits.step_compact),
   ("lem:extension", ``MarkedSplits.step_hidden),
   ("thm:markers", ``MarkedSplits.mark_budget),
   ("thm:markers", ``MarkedSplits.mark_invisible),
   ("lem:chains", ``MarkedSplits.strict_chain_paths),
   ("lem:chains", ``MarkedSplits.disjoint_parents),
   ("lem:sides", ``MarkedSplits.generator_sides),
   ("lem:sides", ``MarkedSplits.anchor_reduction_size),
   ("lem:crossing", ``MarkedSplits.shared_propagation),
   ("lem:crossing", ``MarkedSplits.local_crossing),
   ("lem:crossing", ``MarkedSplits.splitting_defect),
   ("lem:crossing", ``MarkedSplits.splitting_rank),
   ("lem:crossing", ``MarkedSplits.conflict_cap),
   ("thm:split", ``MarkedSplits.splitting_display),
   ("thm:split", ``MarkedSplits.crossing_reconstruction),
   ("lem:closure", ``MarkedSplits.closure_sound),
   ("lem:closure", ``MarkedSplits.closure_partition),
   ("lem:closure", ``MarkedSplits.realize_slots),
   ("thm:ports", ``MarkedSplits.port_defect),
   ("thm:ports", ``MarkedSplits.port_reconstruction),
   ("lem:encode", ``MarkedSplits.accurate_code),
   ("lem:encode", ``MarkedSplits.instructions_of_cover),
   ("lem:encode", ``MarkedSplits.seed_budget),
   ("thm:guesses", ``MarkedSplits.coded_witness),
   ("thm:guesses", ``MarkedSplits.partial_code),
   ("lem:orders", ``MarkedSplits.pairing_budget),
   ("lem:orders", ``MarkedSplits.width_pairing_budget),
   ("lem:orders", ``MarkedSplits.global_schedule),
   ("lem:orders", ``MarkedSplits.width_pairing_complete),
   ("lem:visible", ``MarkedSplits.reverse_identification),
   ("lem:visible", ``MarkedSplits.bridge_budget),
   ("thm:exact", ``MarkedSplits.bridge_reconstruction),
   ("thm:exact", ``MarkedSplits.exact_bridge_rank),
   ("thm:exact", ``MarkedSplits.tight_empty_code),
   ("lem:extension", ``MarkedSplits.step_agrees)]

elab "#audit_marked" : command => do
  let env ← getEnv
  let included : List Name := [`MarkedSplits, `MarkedSplits.Augment, `MarkedSplits.Branch, `MarkedSplits.ChainModel, `MarkedSplits.Chains, `MarkedSplits.Closure, `MarkedSplits.Copies, `MarkedSplits.CopyShape, `MarkedSplits.Crossing, `MarkedSplits.Cuts, `MarkedSplits.Defs, `MarkedSplits.Encode, `MarkedSplits.Hull, `MarkedSplits.Insert, `MarkedSplits.Laminar, `MarkedSplits.Lifts, `MarkedSplits.Mark, `MarkedSplits.Marker, `MarkedSplits.Model, `MarkedSplits.OrderBounds, `MarkedSplits.Ordering, `MarkedSplits.Paths, `MarkedSplits.Ports, `MarkedSplits.Profile, `MarkedSplits.Pruning, `MarkedSplits.Rank, `MarkedSplits.Reduction, `MarkedSplits.Restriction, `MarkedSplits.Schedules, `MarkedSplits.Solution, `MarkedSplits.Step, `MarkedSplits.Switch, `MarkedSplits.Visibility]
  let required : List Name := [`MarkedSplits.marker_size, `MarkedSplits.marker_rank, `MarkedSplits.marker_acyclic, `MarkedSplits.split_arc_preserves_path, `MarkedSplits.old_path_in_marked_image, `MarkedSplits.new_marker_reachable, `MarkedSplits.colour_branches_at_marker, `MarkedSplits.colour_branches_at_original_split, `MarkedSplits.rank_indegree_excess, `MarkedSplits.reticulations_bounded_by_rank, `MarkedSplits.contracted_tree_edge_bound, `MarkedSplits.forest_cut_budget, `MarkedSplits.width_enumeration_bound, `MarkedSplits.available_order_enumerated, `MarkedSplits.width_bounds_frontier, `MarkedSplits.shared_arc_excludes_hidden, `MarkedSplits.missing_forks_bound, `MarkedSplits.hidden_bound, `MarkedSplits.hidden_cap, `MarkedSplits.serial_bound, `MarkedSplits.fork_count, `MarkedSplits.fork_injective, `MarkedSplits.compact.good, `MarkedSplits.hidden_off_hull, `MarkedSplits.outside_hull, `MarkedSplits.deletion_bound, `MarkedSplits.cut_characterization, `MarkedSplits.projection_bound, `MarkedSplits.candidates_bound, `MarkedSplits.recover_forest, `MarkedSplits.augmented_complete, `MarkedSplits.augmented_forest_list, `MarkedSplits.image_extension, `MarkedSplits.lift_spanning, `MarkedSplits.old_clades, `MarkedSplits.insert_forest, `MarkedSplits.step_compact, `MarkedSplits.step_hidden, `MarkedSplits.mark_budget, `MarkedSplits.mark_invisible, `MarkedSplits.strict_chain_paths, `MarkedSplits.disjoint_parents, `MarkedSplits.generator_sides, `MarkedSplits.anchor_reduction_size, `MarkedSplits.shared_propagation, `MarkedSplits.local_crossing, `MarkedSplits.splitting_defect, `MarkedSplits.splitting_rank, `MarkedSplits.conflict_cap, `MarkedSplits.splitting_display, `MarkedSplits.crossing_reconstruction, `MarkedSplits.closure_sound, `MarkedSplits.closure_partition, `MarkedSplits.realize_slots, `MarkedSplits.port_defect, `MarkedSplits.port_reconstruction, `MarkedSplits.accurate_code, `MarkedSplits.instructions_of_cover, `MarkedSplits.seed_budget, `MarkedSplits.coded_witness, `MarkedSplits.partial_code, `MarkedSplits.pairing_budget, `MarkedSplits.width_pairing_budget, `MarkedSplits.global_schedule, `MarkedSplits.width_pairing_complete, `MarkedSplits.reverse_identification, `MarkedSplits.bridge_budget, `MarkedSplits.bridge_reconstruction, `MarkedSplits.exact_bridge_rank, `MarkedSplits.tight_empty_code]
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

#audit_marked
