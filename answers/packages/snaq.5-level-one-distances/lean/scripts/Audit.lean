module
public meta import Lean.Elab.Command
import all RootedEdgeSupport
import all RootedEdgeSupport.Alignment
import all RootedEdgeSupport.Caterpillar
import all RootedEdgeSupport.Context
import all RootedEdgeSupport.Counts
import all RootedEdgeSupport.Cycles
import all RootedEdgeSupport.Defs
import all RootedEdgeSupport.GraphModel
import all RootedEdgeSupport.Invariance
import all RootedEdgeSupport.Matching
import all RootedEdgeSupport.Metric
import all RootedEdgeSupport.Model
import all RootedEdgeSupport.NNI
import all RootedEdgeSupport.NNIModel
import all RootedEdgeSupport.Packing
import all RootedEdgeSupport.PackingModel
import all RootedEdgeSupport.Projection
import all RootedEdgeSupport.Radius
import all RootedEdgeSupport.Relabel
import all RootedEdgeSupport.Rooted
import all RootedEdgeSupport.Scope
import all RootedEdgeSupport.ScopeModel
import all RootedEdgeSupport.Solution
import all RootedEdgeSupport.Spine
import all RootedEdgeSupport.Statements
import all RootedEdgeSupport.Support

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
  [("lem:orientation", ``RootedEdgeSupport.orientation_unique),
   ("th:metric", ``RootedEdgeSupport.rooted_metric),
   ("th:metric", ``RootedEdgeSupport.rooting_distance_one),
   ("th:metric", ``RootedEdgeSupport.marked_move_distance_one),
   ("th:metric", ``RootedEdgeSupport.projected_metric),
   ("th:metric", ``RootedEdgeSupport.projected_move_distance_one),
   ("th:example", ``RootedEdgeSupport.caterpillar_nakhleh),
   ("th:edges", ``RootedEdgeSupport.cycle_key_symmetry),
   ("th:edges", ``RootedEdgeSupport.placement_keys_injective),
   ("th:matching", ``RootedEdgeSupport.matching_key_count),
   ("th:support", ``RootedEdgeSupport.edge_support_sum),
   ("th:alignment", ``RootedEdgeSupport.Net.align_once),
   ("th:alignment", ``RootedEdgeSupport.Net.topology_metric),
   ("th:alignment", ``RootedEdgeSupport.Net.alignment_formula),
   ("th:example", ``RootedEdgeSupport.caterpillar_distinct),
   ("th:contexts", ``RootedEdgeSupport.Net.context_invariance),
   ("th:edges", ``RootedEdgeSupport.orbit_criterion),
   ("th:contexts", ``RootedEdgeSupport.Net.agreement_invariance),
   ("th:contexts", ``RootedEdgeSupport.Net.support_invariance),
   ("th:matching", ``RootedEdgeSupport.matching_multiplicities),
   ("lem:orientation", ``RootedEdgeSupport.orientation_recovery),
   ("lem:lifts", ``RootedEdgeSupport.edit_metric),
   ("lem:lifts", ``RootedEdgeSupport.lift_metric),
   ("lem:lifts", ``RootedEdgeSupport.charge_test),
   ("lem:lifts", ``RootedEdgeSupport.charge_metric),
   ("lem:lifts", ``RootedEdgeSupport.uniform_response),
   ("th:example", ``RootedEdgeSupport.Net.nni_projection),
   ("lem:packing", ``RootedEdgeSupport.Net.pack_valid),
   ("lem:packing", ``RootedEdgeSupport.Net.pack_overlap),
   ("th:alignment", ``RootedEdgeSupport.Net.forgetting_contracts),
   ("th:alignment", ``RootedEdgeSupport.Net.shared_occurrences),
   ("th:contexts", ``RootedEdgeSupport.Net.context_refines),
   ("th:full", ``RootedEdgeSupport.Net.context_complete),
   ("lem:packing", ``RootedEdgeSupport.Net.topology_criterion),
   ("lem:packing", ``RootedEdgeSupport.Net.preserve_slots),
   ("th:root", ``RootedEdgeSupport.Net.graph_root_metric),
   ("th:root", ``RootedEdgeSupport.Net.edit_criterion),
   ("th:root", ``RootedEdgeSupport.Net.two_replacements),
   ("th:full", ``RootedEdgeSupport.Net.radius_exists),
   ("th:full", ``RootedEdgeSupport.Net.full_match),
   ("th:contexts", ``RootedEdgeSupport.Net.matching_order),
   ("th:support", ``RootedEdgeSupport.share_characterization),
   ("th:support", ``RootedEdgeSupport.support_multiplicities)]

elab "#audit_edges" : command => do
  let env ← getEnv
  let included : List Name := [`RootedEdgeSupport, `RootedEdgeSupport.Alignment, `RootedEdgeSupport.Caterpillar, `RootedEdgeSupport.Context, `RootedEdgeSupport.Counts, `RootedEdgeSupport.Cycles, `RootedEdgeSupport.Defs, `RootedEdgeSupport.GraphModel, `RootedEdgeSupport.Invariance, `RootedEdgeSupport.Matching, `RootedEdgeSupport.Metric, `RootedEdgeSupport.Model, `RootedEdgeSupport.NNI, `RootedEdgeSupport.NNIModel, `RootedEdgeSupport.Packing, `RootedEdgeSupport.PackingModel, `RootedEdgeSupport.Projection, `RootedEdgeSupport.Radius, `RootedEdgeSupport.Relabel, `RootedEdgeSupport.Rooted, `RootedEdgeSupport.Scope, `RootedEdgeSupport.ScopeModel, `RootedEdgeSupport.Solution, `RootedEdgeSupport.Spine, `RootedEdgeSupport.Statements, `RootedEdgeSupport.Support]
  let required : List Name := [`RootedEdgeSupportChallenge.orientation_unique, `RootedEdgeSupportChallenge.rooted_metric, `RootedEdgeSupportChallenge.rooting_distance_one, `RootedEdgeSupportChallenge.marked_move_distance_one, `RootedEdgeSupportChallenge.projected_metric, `RootedEdgeSupportChallenge.projected_move_distance_one, `RootedEdgeSupportChallenge.caterpillar_nakhleh, `RootedEdgeSupportChallenge.cycle_key_symmetry, `RootedEdgeSupportChallenge.placement_keys_injective, `RootedEdgeSupportChallenge.matching_key_count, `RootedEdgeSupportChallenge.edge_support_sum, `RootedEdgeSupportChallenge.align_once, `RootedEdgeSupportChallenge.topology_metric, `RootedEdgeSupportChallenge.alignment_formula, `RootedEdgeSupportChallenge.caterpillar_distinct, `RootedEdgeSupportChallenge.context_invariance, `RootedEdgeSupportChallenge.orbit_criterion, `RootedEdgeSupportChallenge.agreement_invariance, `RootedEdgeSupportChallenge.support_invariance, `RootedEdgeSupportChallenge.matching_multiplicities, `RootedEdgeSupportChallenge.orientation_recovery, `RootedEdgeSupportChallenge.edit_metric, `RootedEdgeSupportChallenge.lift_metric, `RootedEdgeSupportChallenge.charge_test, `RootedEdgeSupportChallenge.charge_metric, `RootedEdgeSupportChallenge.uniform_response, `RootedEdgeSupportChallenge.nni_projection, `RootedEdgeSupportChallenge.pack_valid, `RootedEdgeSupportChallenge.pack_overlap, `RootedEdgeSupportChallenge.forgetting_contracts, `RootedEdgeSupportChallenge.shared_occurrences, `RootedEdgeSupportChallenge.context_refines, `RootedEdgeSupportChallenge.context_complete, `RootedEdgeSupportChallenge.topology_criterion, `RootedEdgeSupportChallenge.preserve_slots, `RootedEdgeSupportChallenge.graph_root_metric, `RootedEdgeSupportChallenge.edit_criterion, `RootedEdgeSupportChallenge.two_replacements, `RootedEdgeSupportChallenge.radius_exists, `RootedEdgeSupportChallenge.full_match, `RootedEdgeSupportChallenge.matching_order, `RootedEdgeSupportChallenge.share_characterization, `RootedEdgeSupportChallenge.support_multiplicities]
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

#audit_edges
