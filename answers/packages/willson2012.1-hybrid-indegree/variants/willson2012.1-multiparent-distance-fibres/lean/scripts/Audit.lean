module
public meta import Lean.Elab.Command
import all MultiParent
import all MultiParent.Boundary
import all MultiParent.BoundaryDefs
import all MultiParent.Cherry
import all MultiParent.CladeDefs
import all MultiParent.Clades
import all MultiParent.Core
import all MultiParent.CoreDefs
import all MultiParent.Decode
import all MultiParent.Defs
import all MultiParent.Design
import all MultiParent.Distances
import all MultiParent.Fibres
import all MultiParent.Identifiability
import all MultiParent.Main
import all MultiParent.Metric
import all MultiParent.MetricDefs
import all MultiParent.Positive
import all MultiParent.Sampling
import all MultiParent.Scaffold
import all MultiParent.Segment
import all MultiParent.Solution
import all MultiParent.Tree
import all MultiParent.TreeDefs
import all MultiParent.Witness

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
  [("lem:sums", ``MultiParent.sum_times_constant),
   ("lem:sums", ``MultiParent.sum_indicator),
   ("lem:sums", ``MultiParent.weighted_constant),
   ("lem:sums", ``MultiParent.increase_exists),
   ("thm:scaffold", ``MultiParent.attachment_row_sum),
   ("thm:scaffold", ``MultiParent.scaffold_pendant_inverse),
   ("thm:scaffold", ``MultiParent.scaffold_child_inverse),
   ("thm:scaffold", ``MultiParent.scaffold_identifiable),
   ("thm:scaffold", ``MultiParent.decode_diagonal),
   ("thm:scaffold", ``MultiParent.decode_anchor),
   ("thm:scaffold", ``MultiParent.decode_pair),
   ("thm:scaffold", ``MultiParent.decode_hybrid),
   ("thm:scaffold", ``MultiParent.decode_data),
   ("thm:scaffold", ``MultiParent.decode_inverse),
   ("thm:scaffold", ``MultiParent.weighted_pendant_eq),
   ("thm:scaffold", ``MultiParent.weighted_pendant_data),
   ("thm:scaffold", ``MultiParent.affine_child_data),
   ("thm:scaffold", ``MultiParent.affine_child_eq),
   ("lem:witness", ``MultiParent.witness_pendant),
   ("lem:witness", ``MultiParent.witness_observations),
   ("thm:metric", ``MultiParent.twice_bound),
   ("thm:metric", ``MultiParent.feasible_of_metric),
   ("thm:metric", ``MultiParent.metric_of_feasible),
   ("thm:metric", ``MultiParent.metric_fiber),
   ("thm:metric", ``MultiParent.metric_image),
   ("cor:segment", ``MultiParent.sum_mix),
   ("cor:segment", ``MultiParent.mix_dot),
   ("cor:segment", ``MultiParent.mix_pendant),
   ("cor:segment", ``MultiParent.mix_child),
   ("cor:segment", ``MultiParent.mix_law),
   ("cor:segment", ``MultiParent.mix_bound),
   ("cor:segment", ``MultiParent.mix_side_bound),
   ("cor:segment", ``MultiParent.feasible_segment),
   ("cor:segment", ``MultiParent.mix_injective),
   ("cor:segment", ``MultiParent.metric_segment),
   ("lem:core", ``MultiParent.graft_diagonal),
   ("lem:core", ``MultiParent.graft_metric),
   ("lem:core", ``MultiParent.graft_totals),
   ("lem:core", ``MultiParent.decode_graft),
   ("lem:core", ``MultiParent.forked_bound),
   ("lem:core", ``MultiParent.forked_lift),
   ("lem:core", ``MultiParent.forked_unique),
   ("thm:graft", ``MultiParent.graft_interior),
   ("thm:graft", ``MultiParent.interior_graft),
   ("thm:graft", ``MultiParent.interior_realization),
   ("thm:graft", ``MultiParent.positive_graft_fiber),
   ("thm:step", ``MultiParent.positive_step),
   ("thm:step", ``MultiParent.common_step),
   ("thm:step", ``MultiParent.calibration_mix),
   ("thm:step", ``MultiParent.interior_step),
   ("thm:step", ``MultiParent.interior_unique),
   ("thm:step", ``MultiParent.graft_identifiable),
   ("lem:design", ``MultiParent.design_row),
   ("lem:design", ``MultiParent.design_calibration),
   ("lem:design", ``MultiParent.short_system),
   ("lem:design", ``MultiParent.incomplete_calibration),
   ("lem:design", ``MultiParent.graft_sampling_required),
   ("lem:clades", ``MultiParent.shared_symm),
   ("lem:clades", ``MultiParent.shared_nonneg),
   ("lem:clades", ``MultiParent.shared_le),
   ("lem:clades", ``MultiParent.shared_nested),
   ("lem:clades", ``MultiParent.clade_overlap),
   ("lem:clades", ``MultiParent.clade_tree),
   ("lem:cherry", ``MultiParent.overlap_symm),
   ("lem:cherry", ``MultiParent.overlap_nonneg),
   ("lem:cherry", ``MultiParent.overlap_le),
   ("lem:cherry", ``MultiParent.cherry_exists),
   ("lem:cherry", ``MultiParent.cherry_agree),
   ("lem:cherry", ``MultiParent.coalesce_sum),
   ("lem:cherry", ``MultiParent.coalesce_total),
   ("lem:cherry", ``MultiParent.coalesce_outside),
   ("lem:cherry", ``MultiParent.cherry_rows),
   ("lem:cherry", ``MultiParent.diagonal_shift),
   ("lem:cherry", ``MultiParent.coalesce_inside),
   ("lem:cherry", ``MultiParent.no_positive),
   ("lem:cherry", ``MultiParent.supporting_leaf),
   ("thm:tree", ``MultiParent.design_graft),
   ("thm:tree", ``MultiParent.signed_row),
   ("thm:tree", ``MultiParent.tree_calibration),
   ("thm:tree", ``MultiParent.tree_sampling),
   ("thm:tree", ``MultiParent.tree_witness_sampling),
   ("lem:summary", ``MultiParent.weighted_hybrid),
   ("lem:summary", ``MultiParent.distance_eq_summary),
   ("lem:summary", ``MultiParent.sameDistances_of_summary_eq),
   ("lem:summary", ``MultiParent.recover_trunk),
   ("lem:summary", ``MultiParent.recover_total),
   ("lem:summary", ``MultiParent.recover_mass),
   ("lem:summary", ``MultiParent.recover_child),
   ("lem:summary", ``MultiParent.recover_markedArm),
   ("lem:summary", ``MultiParent.recover_witness),
   ("lem:summary", ``MultiParent.summary_eq_of_sameDistances),
   ("lem:summary", ``MultiParent.sameDistances_iff_summary_eq),
   ("thm:fibre", ``MultiParent.mass_pos),
   ("thm:fibre", ``MultiParent.total_pos),
   ("thm:fibre", ``MultiParent.self_in_fiber),
   ("thm:fibre", ``MultiParent.probabilityFiber_iff),
   ("thm:fibre", ``MultiParent.reparameterize_valid),
   ("thm:fibre", ``MultiParent.summary_reassemble),
   ("thm:fibre", ``MultiParent.reparameterize_summary),
   ("thm:fibre", ``MultiParent.reparameterize_self),
   ("thm:fibre", ``MultiParent.fiber_of_summary_eq),
   ("thm:fibre", ``MultiParent.quotient_of_summary_eq),
   ("thm:fibre", ``MultiParent.eq_reparameterize_of_summary_eq),
   ("thm:fibre", ``MultiParent.fiber_realization),
   ("thm:fibre", ``MultiParent.complete_fiber),
   ("thm:fibre", ``MultiParent.known_probabilities_identify),
   ("thm:sampling", ``MultiParent.probabilities_unique_of_sampling),
   ("thm:sampling", ``MultiParent.identifiable_of_sampling),
   ("thm:sampling", ``MultiParent.lower_lt_probability),
   ("thm:sampling", ``MultiParent.sum_shift),
   ("thm:sampling", ``MultiParent.transfer_in_fiber),
   ("thm:sampling", ``MultiParent.transfer_distinct),
   ("thm:sampling", ``MultiParent.transfer_parameters_distinct),
   ("thm:sampling", ``MultiParent.two_uncalibrated_ambiguity),
   ("thm:sampling", ``MultiParent.identifiable_iff_sampling),
   ("thm:edge", ``MultiParent.boundary_mass_bound),
   ("thm:edge", ``MultiParent.boundary_of_summary),
   ("thm:edge", ``MultiParent.boundary_realization),
   ("thm:edge", ``MultiParent.boundary_fiber),
   ("thm:edge", ``MultiParent.slack_gap),
   ("thm:edge", ``MultiParent.weak_lower_bound),
   ("thm:edge", ``MultiParent.rigid_probabilities),
   ("thm:edge", ``MultiParent.boundary_transfer),
   ("thm:edge", ``MultiParent.boundary_sampling)]

elab "#verify_multiparent" : command => do
  let env ← getEnv
  let included : List Name := [`MultiParent, `MultiParent.Boundary, `MultiParent.BoundaryDefs, `MultiParent.Cherry, `MultiParent.CladeDefs, `MultiParent.Clades, `MultiParent.Core, `MultiParent.CoreDefs, `MultiParent.Decode, `MultiParent.Defs, `MultiParent.Design, `MultiParent.Distances, `MultiParent.Fibres, `MultiParent.Identifiability, `MultiParent.Main, `MultiParent.Metric, `MultiParent.MetricDefs, `MultiParent.Positive, `MultiParent.Sampling, `MultiParent.Scaffold, `MultiParent.Segment, `MultiParent.Solution, `MultiParent.Tree, `MultiParent.TreeDefs, `MultiParent.Witness]
  let required : List Name := [`MultiParentChallenge.sum_times_constant, `MultiParentChallenge.sum_indicator, `MultiParentChallenge.weighted_constant, `MultiParentChallenge.increase_exists, `MultiParentChallenge.attachment_row_sum, `MultiParentChallenge.scaffold_pendant_inverse, `MultiParentChallenge.scaffold_child_inverse, `MultiParentChallenge.scaffold_identifiable, `MultiParentChallenge.decode_diagonal, `MultiParentChallenge.decode_anchor, `MultiParentChallenge.decode_pair, `MultiParentChallenge.decode_hybrid, `MultiParentChallenge.decode_data, `MultiParentChallenge.decode_inverse, `MultiParentChallenge.weighted_pendant_eq, `MultiParentChallenge.weighted_pendant_data, `MultiParentChallenge.affine_child_data, `MultiParentChallenge.affine_child_eq, `MultiParentChallenge.witness_pendant, `MultiParentChallenge.witness_observations, `MultiParentChallenge.twice_bound, `MultiParentChallenge.feasible_of_metric, `MultiParentChallenge.metric_of_feasible, `MultiParentChallenge.metric_fiber, `MultiParentChallenge.metric_image, `MultiParentChallenge.sum_mix, `MultiParentChallenge.mix_dot, `MultiParentChallenge.mix_pendant, `MultiParentChallenge.mix_child, `MultiParentChallenge.mix_law, `MultiParentChallenge.mix_bound, `MultiParentChallenge.mix_side_bound, `MultiParentChallenge.feasible_segment, `MultiParentChallenge.mix_injective, `MultiParentChallenge.metric_segment, `MultiParentChallenge.graft_diagonal, `MultiParentChallenge.graft_metric, `MultiParentChallenge.graft_totals, `MultiParentChallenge.decode_graft, `MultiParentChallenge.forked_bound, `MultiParentChallenge.forked_lift, `MultiParentChallenge.forked_unique, `MultiParentChallenge.graft_interior, `MultiParentChallenge.interior_graft, `MultiParentChallenge.interior_realization, `MultiParentChallenge.positive_graft_fiber, `MultiParentChallenge.positive_step, `MultiParentChallenge.common_step, `MultiParentChallenge.calibration_mix, `MultiParentChallenge.interior_step, `MultiParentChallenge.interior_unique, `MultiParentChallenge.graft_identifiable, `MultiParentChallenge.design_row, `MultiParentChallenge.design_calibration, `MultiParentChallenge.short_system, `MultiParentChallenge.incomplete_calibration, `MultiParentChallenge.graft_sampling_required, `MultiParentChallenge.shared_symm, `MultiParentChallenge.shared_nonneg, `MultiParentChallenge.shared_le, `MultiParentChallenge.shared_nested, `MultiParentChallenge.clade_overlap, `MultiParentChallenge.clade_tree, `MultiParentChallenge.overlap_symm, `MultiParentChallenge.overlap_nonneg, `MultiParentChallenge.overlap_le, `MultiParentChallenge.cherry_exists, `MultiParentChallenge.cherry_agree, `MultiParentChallenge.coalesce_sum, `MultiParentChallenge.coalesce_total, `MultiParentChallenge.coalesce_outside, `MultiParentChallenge.cherry_rows, `MultiParentChallenge.diagonal_shift, `MultiParentChallenge.coalesce_inside, `MultiParentChallenge.no_positive, `MultiParentChallenge.supporting_leaf, `MultiParentChallenge.design_graft, `MultiParentChallenge.signed_row, `MultiParentChallenge.tree_calibration, `MultiParentChallenge.tree_sampling, `MultiParentChallenge.tree_witness_sampling, `MultiParentChallenge.weighted_hybrid, `MultiParentChallenge.distance_eq_summary, `MultiParentChallenge.sameDistances_of_summary_eq, `MultiParentChallenge.recover_trunk, `MultiParentChallenge.recover_total, `MultiParentChallenge.recover_mass, `MultiParentChallenge.recover_child, `MultiParentChallenge.recover_markedArm, `MultiParentChallenge.recover_witness, `MultiParentChallenge.summary_eq_of_sameDistances, `MultiParentChallenge.sameDistances_iff_summary_eq, `MultiParentChallenge.mass_pos, `MultiParentChallenge.total_pos, `MultiParentChallenge.self_in_fiber, `MultiParentChallenge.probabilityFiber_iff, `MultiParentChallenge.reparameterize_valid, `MultiParentChallenge.summary_reassemble, `MultiParentChallenge.reparameterize_summary, `MultiParentChallenge.reparameterize_self, `MultiParentChallenge.fiber_of_summary_eq, `MultiParentChallenge.quotient_of_summary_eq, `MultiParentChallenge.eq_reparameterize_of_summary_eq, `MultiParentChallenge.fiber_realization, `MultiParentChallenge.complete_fiber, `MultiParentChallenge.known_probabilities_identify, `MultiParentChallenge.probabilities_unique_of_sampling, `MultiParentChallenge.identifiable_of_sampling, `MultiParentChallenge.lower_lt_probability, `MultiParentChallenge.sum_shift, `MultiParentChallenge.transfer_in_fiber, `MultiParentChallenge.transfer_distinct, `MultiParentChallenge.transfer_parameters_distinct, `MultiParentChallenge.two_uncalibrated_ambiguity, `MultiParentChallenge.identifiable_iff_sampling, `MultiParentChallenge.boundary_mass_bound, `MultiParentChallenge.boundary_of_summary, `MultiParentChallenge.boundary_realization, `MultiParentChallenge.boundary_fiber, `MultiParentChallenge.slack_gap, `MultiParentChallenge.weak_lower_bound, `MultiParentChallenge.rigid_probabilities, `MultiParentChallenge.boundary_transfer, `MultiParentChallenge.boundary_sampling]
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

#verify_multiparent
