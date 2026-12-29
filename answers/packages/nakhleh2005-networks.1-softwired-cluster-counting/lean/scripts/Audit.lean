module
public meta import Lean.Elab.Command
import all SoftwiredCounting
import all SoftwiredCounting.Amplification
import all SoftwiredCounting.Contraction
import all SoftwiredCounting.Counting
import all SoftwiredCounting.Defs
import all SoftwiredCounting.Formula
import all SoftwiredCounting.FormulaDefs
import all SoftwiredCounting.Hierarchy
import all SoftwiredCounting.HierarchyDefs
import all SoftwiredCounting.Main
import all SoftwiredCounting.Membership
import all SoftwiredCounting.Panel
import all SoftwiredCounting.PanelDefs
import all SoftwiredCounting.Paths
import all SoftwiredCounting.Reduction
import all SoftwiredCounting.ReductionDefs
import all SoftwiredCounting.Solution
import all SoftwiredCounting.Structure
import all SoftwiredCounting.Tapes
import all SoftwiredCounting.Trace
import all SoftwiredCounting.TraceDefs
import all SoftwiredCounting.WeightDefs
import all SoftwiredCounting.Witness
import all SoftwiredCounting.WitnessDefs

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
  [("lem:keys", ``SoftwiredCounting.subtree_order),
   ("lem:keys", ``SoftwiredCounting.subtree_injective),
   ("lem:keys", ``SoftwiredCounting.hierarchy_key),
   ("thm:distinct", ``SoftwiredCounting.distinct_count),
   ("lem:forced", ``SoftwiredCounting.sole_intersection),
   ("lem:forced", ``SoftwiredCounting.forced_mark),
   ("thm:witness", ``SoftwiredCounting.witness_criterion),
   ("thm:unique", ``SoftwiredCounting.choice_unique),
   ("thm:unique", ``SoftwiredCounting.temporal_incomparable),
   ("lem:paths", ``SoftwiredCounting.reaches_iff_desc),
   ("lem:paths", ``SoftwiredCounting.cluster_membership_iff_path),
   ("lem:paths", ``SoftwiredCounting.cluster_nonempty),
   ("lem:compact", ``SoftwiredCounting.contraction_preserves_cluster_family),
   ("lem:normal", ``SoftwiredCounting.arc_clock),
   ("lem:normal", ``SoftwiredCounting.leaf_clock),
   ("lem:normal", ``SoftwiredCounting.acyclic),
   ("lem:normal", ``SoftwiredCounting.tree_parent_unique),
   ("lem:normal", ``SoftwiredCounting.no_shortcut),
   ("lem:codes", ``SoftwiredCounting.encode_injective),
   ("lem:codes", ``SoftwiredCounting.properClusters_eq_image),
   ("thm:count", ``SoftwiredCounting.exact_cluster_count),
   ("thm:count", ``SoftwiredCounting.root_inclusive_count),
   ("lem:triangle", ``SoftwiredCounting.triangle_distinct),
   ("lem:triangle", ``SoftwiredCounting.triangleScore_eq_top_iff),
   ("lem:triangle", ``SoftwiredCounting.triangle_top_count),
   ("thm:hard", ``SoftwiredCounting.amplified_partition),
   ("thm:hard", ``SoftwiredCounting.partition_recovers_independent_sets),
   ("thm:hard", ``SoftwiredCounting.cluster_count_recovers_independent_sets),
   ("lem:pair", ``SoftwiredCounting.pair_select),
   ("lem:pair", ``SoftwiredCounting.panel_realization),
   ("lem:pair", ``SoftwiredCounting.fixed_output),
   ("thm:row", ``SoftwiredCounting.forced_row_bound),
   ("thm:row", ``SoftwiredCounting.panel_decode),
   ("lem:signs", ``SoftwiredCounting.signed_reconstruction),
   ("lem:signs", ``SoftwiredCounting.signed_satisfaction),
   ("lem:signs", ``SoftwiredCounting.projected_models),
   ("lem:spine", ``SoftwiredCounting.side_code_injective),
   ("lem:spine", ``SoftwiredCounting.local_tape_bound),
   ("lem:spine", ``SoftwiredCounting.spine_decode),
   ("lem:spine", ``SoftwiredCounting.routed_decode),
   ("lem:traces", ``SoftwiredCounting.marker_row),
   ("lem:traces", ``SoftwiredCounting.trace_routes),
   ("thm:projected", ``SoftwiredCounting.model_decoder),
   ("thm:projected", ``SoftwiredCounting.trace_decoder)]

elab "#verify_softwiredcounting" : command => do
  let env ← getEnv
  let included : List Name := [`SoftwiredCounting, `SoftwiredCounting.Amplification, `SoftwiredCounting.Contraction, `SoftwiredCounting.Counting, `SoftwiredCounting.Defs, `SoftwiredCounting.Formula, `SoftwiredCounting.FormulaDefs, `SoftwiredCounting.Hierarchy, `SoftwiredCounting.HierarchyDefs, `SoftwiredCounting.Main, `SoftwiredCounting.Membership, `SoftwiredCounting.Panel, `SoftwiredCounting.PanelDefs, `SoftwiredCounting.Paths, `SoftwiredCounting.Reduction, `SoftwiredCounting.ReductionDefs, `SoftwiredCounting.Solution, `SoftwiredCounting.Structure, `SoftwiredCounting.Tapes, `SoftwiredCounting.Trace, `SoftwiredCounting.TraceDefs, `SoftwiredCounting.WeightDefs, `SoftwiredCounting.Witness, `SoftwiredCounting.WitnessDefs]
  let required : List Name := [`SoftwiredCountingChallenge.subtree_order, `SoftwiredCountingChallenge.subtree_injective, `SoftwiredCountingChallenge.hierarchy_key, `SoftwiredCountingChallenge.distinct_count, `SoftwiredCountingChallenge.sole_intersection, `SoftwiredCountingChallenge.forced_mark, `SoftwiredCountingChallenge.witness_criterion, `SoftwiredCountingChallenge.choice_unique, `SoftwiredCountingChallenge.temporal_incomparable, `SoftwiredCountingChallenge.reaches_iff_desc, `SoftwiredCountingChallenge.cluster_membership_iff_path, `SoftwiredCountingChallenge.cluster_nonempty, `SoftwiredCountingChallenge.contraction_preserves_cluster_family, `SoftwiredCountingChallenge.arc_clock, `SoftwiredCountingChallenge.leaf_clock, `SoftwiredCountingChallenge.acyclic, `SoftwiredCountingChallenge.tree_parent_unique, `SoftwiredCountingChallenge.no_shortcut, `SoftwiredCountingChallenge.encode_injective, `SoftwiredCountingChallenge.properClusters_eq_image, `SoftwiredCountingChallenge.exact_cluster_count, `SoftwiredCountingChallenge.root_inclusive_count, `SoftwiredCountingChallenge.triangle_distinct, `SoftwiredCountingChallenge.triangleScore_eq_top_iff, `SoftwiredCountingChallenge.triangle_top_count, `SoftwiredCountingChallenge.amplified_partition, `SoftwiredCountingChallenge.partition_recovers_independent_sets, `SoftwiredCountingChallenge.cluster_count_recovers_independent_sets, `SoftwiredCountingChallenge.pair_select, `SoftwiredCountingChallenge.panel_realization, `SoftwiredCountingChallenge.fixed_output, `SoftwiredCountingChallenge.forced_row_bound, `SoftwiredCountingChallenge.panel_decode, `SoftwiredCountingChallenge.signed_reconstruction, `SoftwiredCountingChallenge.signed_satisfaction, `SoftwiredCountingChallenge.projected_models, `SoftwiredCountingChallenge.side_code_injective, `SoftwiredCountingChallenge.local_tape_bound, `SoftwiredCountingChallenge.spine_decode, `SoftwiredCountingChallenge.routed_decode, `SoftwiredCountingChallenge.marker_row, `SoftwiredCountingChallenge.trace_routes, `SoftwiredCountingChallenge.model_decoder, `SoftwiredCountingChallenge.trace_decoder]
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

#verify_softwiredcounting
