module
public meta import Lean.Elab.Command
import all TomCompletion
import all TomCompletion.Defs
import all TomCompletion.Endpoint
import all TomCompletion.Estimates
import all TomCompletion.IntervalDefs
import all TomCompletion.Main
import all TomCompletion.Metric
import all TomCompletion.Order
import all TomCompletion.Origins
import all TomCompletion.Parents
import all TomCompletion.Quotient
import all TomCompletion.Recovery
import all TomCompletion.Size
import all TomCompletion.Solution
import all TomCompletion.Triple
import all TomCompletion.TripleDefs
import all TomCompletion.WitnessDefs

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
  [("lem:cover", ``TomCompletion.inf_upper_covers),
   ("lem:cover", ``TomCompletion.inf_four_choices),
   ("lem:cover", ``TomCompletion.pair_coverage),
   ("lem:depth", ``TomCompletion.rankGap_mono),
   ("lem:depth", ``TomCompletion.rankGap_strictMono),
   ("lem:depth", ``TomCompletion.originDistance_eq),
   ("lem:depth", ``TomCompletion.depth_bot),
   ("lem:depth", ``TomCompletion.positive_witness),
   ("lem:depth", ``TomCompletion.depth_rankGap),
   ("lem:min", ``TomCompletion.min_close),
   ("lem:min", ``TomCompletion.minSix_close),
   ("lem:min", ``TomCompletion.minSix_eq),
   ("lem:min", ``TomCompletion.common_exact),
   ("lem:min", ``TomCompletion.common_close),
   ("lem:min", ``TomCompletion.completedDistance_close),
   ("lem:min", ``TomCompletion.ancestralSlack_close),
   ("lem:min", ``TomCompletion.overlap_exact),
   ("lem:min", ``TomCompletion.overlap_close),
   ("thm:kernel", ``TomCompletion.inf_lt_of_not_le),
   ("thm:kernel", ``TomCompletion.ancestorCandidate_correct),
   ("thm:kernel", ``TomCompletion.sameCandidate_correct),
   ("thm:kernel", ``TomCompletion.arcCandidate_correct),
   ("thm:kernel", ``TomCompletion.kernel_reconstruction),
   ("thm:kernel", ``TomCompletion.data_reconstruction),
   ("thm:kernel", ``TomCompletion.tom_reconstruction),
   ("thm:kernel", ``TomCompletion.observed_labels),
   ("lem:contrast", ``TomCompletion.shared_error),
   ("lem:contrast", ``TomCompletion.label_test),
   ("lem:contrast", ``TomCompletion.pair_tests),
   ("thm:radius", ``TomCompletion.tom_sharp_reconstruction),
   ("lem:iso", ``TomCompletion.order_realizations),
   ("lem:codes", ``TomCompletion.signature_step),
   ("lem:codes", ``TomCompletion.signature_complete),
   ("lem:scans", ``TomCompletion.estimated_height_strictMono),
   ("lem:scans", ``TomCompletion.maximal_height_parent),
   ("lem:scans", ``TomCompletion.second_parent_selection),
   ("lem:short", ``TomCompletion.parent_label),
   ("lem:short", ``TomCompletion.parent_on_list),
   ("lem:short", ``TomCompletion.list_maximum),
   ("lem:short", ``TomCompletion.list_second),
   ("lem:formula", ``TomCompletion.one_parent_ancestors),
   ("lem:formula", ``TomCompletion.two_parent_ancestors),
   ("lem:formula", ``TomCompletion.sum_indicator),
   ("lem:formula", ``TomCompletion.one_parent_origin),
   ("lem:formula", ``TomCompletion.two_parent_origin),
   ("lem:arbitrary", ``TomCompletion.representative_height_error),
   ("lem:arbitrary", ``TomCompletion.clipped_error),
   ("lem:arbitrary", ``TomCompletion.one_parent_weight_error),
   ("lem:arbitrary", ``TomCompletion.two_parent_weight_error),
   ("lem:arbitrary", ``TomCompletion.tom_one_parent_weight_error),
   ("lem:arbitrary", ``TomCompletion.tom_two_parent_weight_error),
   ("lem:arbitrary", ``TomCompletion.recovered_positive),
   ("lem:witness", ``TomCompletion.witness_meet),
   ("lem:witness", ``TomCompletion.witness_intersection),
   ("lem:witness", ``TomCompletion.hybrid_error),
   ("thm:error", ``TomCompletion.regular_estimate),
   ("thm:error", ``TomCompletion.hybrid_estimate),
   ("thm:error", ``TomCompletion.weight_positive),
   ("thm:error", ``TomCompletion.support_test),
   ("lem:scale", ``TomCompletion.scale_distance),
   ("lem:scale", ``TomCompletion.scale_depth),
   ("lem:scale", ``TomCompletion.scale_fit),
   ("thm:lower", ``TomCompletion.endpoint_models),
   ("thm:lower", ``TomCompletion.topology_obstruction),
   ("thm:weights", ``TomCompletion.weight_models),
   ("thm:weights", ``TomCompletion.weight_values),
   ("thm:weights", ``TomCompletion.two_point_error),
   ("thm:weights", ``TomCompletion.weight_obstruction),
   ("lem:count", ``TomCompletion.vertex_bound),
   ("lem:segments", ``TomCompletion.segment_eq),
   ("lem:segments", ``TomCompletion.extremes_bijective),
   ("lem:segments", ``TomCompletion.endpoint_injective),
   ("lem:segments", ``TomCompletion.hull_size),
   ("lem:segments", ``TomCompletion.segment_breadth),
   ("lem:segments", ``TomCompletion.hull_breadth),
   ("lem:hull", ``TomCompletion.segment_order),
   ("lem:hull", ``TomCompletion.segment_cover),
   ("lem:hull", ``TomCompletion.hull_base),
   ("lem:hull", ``TomCompletion.hull_root_parent),
   ("lem:hull", ``TomCompletion.hull_parent),
   ("lem:hull", ``TomCompletion.hull_tom),
   ("thm:sharp", ``TomCompletion.sharp_size),
   ("thm:sharp", ``TomCompletion.linear_bound_counterexample)]

elab "#verify_tomcompletion" : command => do
  let env ← getEnv
  let included : List Name := [`TomCompletion, `TomCompletion.Defs, `TomCompletion.Endpoint, `TomCompletion.Estimates, `TomCompletion.IntervalDefs, `TomCompletion.Main, `TomCompletion.Metric, `TomCompletion.Order, `TomCompletion.Origins, `TomCompletion.Parents, `TomCompletion.Quotient, `TomCompletion.Recovery, `TomCompletion.Size, `TomCompletion.Solution, `TomCompletion.Triple, `TomCompletion.TripleDefs, `TomCompletion.WitnessDefs]
  let required : List Name := [`TomCompletionChallenge.inf_upper_covers, `TomCompletionChallenge.inf_four_choices, `TomCompletionChallenge.pair_coverage, `TomCompletionChallenge.rankGap_mono, `TomCompletionChallenge.rankGap_strictMono, `TomCompletionChallenge.originDistance_eq, `TomCompletionChallenge.depth_bot, `TomCompletionChallenge.positive_witness, `TomCompletionChallenge.depth_rankGap, `TomCompletionChallenge.min_close, `TomCompletionChallenge.minSix_close, `TomCompletionChallenge.minSix_eq, `TomCompletionChallenge.common_exact, `TomCompletionChallenge.common_close, `TomCompletionChallenge.completedDistance_close, `TomCompletionChallenge.ancestralSlack_close, `TomCompletionChallenge.overlap_exact, `TomCompletionChallenge.overlap_close, `TomCompletionChallenge.inf_lt_of_not_le, `TomCompletionChallenge.ancestorCandidate_correct, `TomCompletionChallenge.sameCandidate_correct, `TomCompletionChallenge.arcCandidate_correct, `TomCompletionChallenge.kernel_reconstruction, `TomCompletionChallenge.data_reconstruction, `TomCompletionChallenge.tom_reconstruction, `TomCompletionChallenge.observed_labels, `TomCompletionChallenge.shared_error, `TomCompletionChallenge.label_test, `TomCompletionChallenge.pair_tests, `TomCompletionChallenge.tom_sharp_reconstruction, `TomCompletionChallenge.order_realizations, `TomCompletionChallenge.signature_step, `TomCompletionChallenge.signature_complete, `TomCompletionChallenge.estimated_height_strictMono, `TomCompletionChallenge.maximal_height_parent, `TomCompletionChallenge.second_parent_selection, `TomCompletionChallenge.parent_label, `TomCompletionChallenge.parent_on_list, `TomCompletionChallenge.list_maximum, `TomCompletionChallenge.list_second, `TomCompletionChallenge.one_parent_ancestors, `TomCompletionChallenge.two_parent_ancestors, `TomCompletionChallenge.sum_indicator, `TomCompletionChallenge.one_parent_origin, `TomCompletionChallenge.two_parent_origin, `TomCompletionChallenge.representative_height_error, `TomCompletionChallenge.clipped_error, `TomCompletionChallenge.one_parent_weight_error, `TomCompletionChallenge.two_parent_weight_error, `TomCompletionChallenge.tom_one_parent_weight_error, `TomCompletionChallenge.tom_two_parent_weight_error, `TomCompletionChallenge.recovered_positive, `TomCompletionChallenge.witness_meet, `TomCompletionChallenge.witness_intersection, `TomCompletionChallenge.hybrid_error, `TomCompletionChallenge.regular_estimate, `TomCompletionChallenge.hybrid_estimate, `TomCompletionChallenge.weight_positive, `TomCompletionChallenge.support_test, `TomCompletionChallenge.scale_distance, `TomCompletionChallenge.scale_depth, `TomCompletionChallenge.scale_fit, `TomCompletionChallenge.endpoint_models, `TomCompletionChallenge.topology_obstruction, `TomCompletionChallenge.weight_models, `TomCompletionChallenge.weight_values, `TomCompletionChallenge.two_point_error, `TomCompletionChallenge.weight_obstruction, `TomCompletionChallenge.vertex_bound, `TomCompletionChallenge.segment_eq, `TomCompletionChallenge.extremes_bijective, `TomCompletionChallenge.endpoint_injective, `TomCompletionChallenge.hull_size, `TomCompletionChallenge.segment_breadth, `TomCompletionChallenge.hull_breadth, `TomCompletionChallenge.segment_order, `TomCompletionChallenge.segment_cover, `TomCompletionChallenge.hull_base, `TomCompletionChallenge.hull_root_parent, `TomCompletionChallenge.hull_parent, `TomCompletionChallenge.hull_tom, `TomCompletionChallenge.sharp_size, `TomCompletionChallenge.linear_bound_counterexample]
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

#verify_tomcompletion
