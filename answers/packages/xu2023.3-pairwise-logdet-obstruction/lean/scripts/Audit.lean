module
public meta import Lean.Elab.Command
import all PairwiseBlob
import all PairwiseBlob.Algebra
import all PairwiseBlob.Balance
import all PairwiseBlob.Barrier
import all PairwiseBlob.Boundary
import all PairwiseBlob.Clock
import all PairwiseBlob.Criterion
import all PairwiseBlob.Crossing
import all PairwiseBlob.Decisions
import all PairwiseBlob.Defs
import all PairwiseBlob.Disjoint
import all PairwiseBlob.Double
import all PairwiseBlob.DoubleDefs
import all PairwiseBlob.Entry
import all PairwiseBlob.ExampleDefs
import all PairwiseBlob.Fixed
import all PairwiseBlob.Generic
import all PairwiseBlob.GenericDefs
import all PairwiseBlob.Graph
import all PairwiseBlob.GraphDefs
import all PairwiseBlob.JC
import all PairwiseBlob.JCDefs
import all PairwiseBlob.Joined
import all PairwiseBlob.JoinedDefs
import all PairwiseBlob.Leg
import all PairwiseBlob.Main
import all PairwiseBlob.Menus
import all PairwiseBlob.Obstruction
import all PairwiseBlob.Order
import all PairwiseBlob.OrderDefs
import all PairwiseBlob.Routes
import all PairwiseBlob.RoutesDefs
import all PairwiseBlob.Selection
import all PairwiseBlob.SelectionDefs
import all PairwiseBlob.Slide
import all PairwiseBlob.SlideDefs
import all PairwiseBlob.Trace
import all PairwiseBlob.TrekDefs
import all PairwiseBlob.Solution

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
  [("thm:graphs", ``PairwiseBlob.cycle_graph_certificate),
   ("thm:graphs", ``PairwiseBlob.triangle_graph_certificate),
   ("thm:graphs", ``PairwiseBlob.joint_graph_certificate),
   ("lem:paths", ``PairwiseBlob.literal_path_certificates),
   ("lem:paths", ``PairwiseBlob.literal_root_path_certificates),
   ("lem:paths", ``PairwiseBlob.joint_path_certificates),
   ("lem:paths", ``PairwiseBlob.oriented_root_paths),
   ("thm:slide", ``PairwiseBlob.linked_from_triangle),
   ("thm:slide", ``PairwiseBlob.linked_from_joint),
   ("thm:slide", ``PairwiseBlob.linked_distances),
   ("thm:slide", ``PairwiseBlob.linked_profiles),
   ("lem:separation", ``PairwiseBlob.Network.split_of_separated),
   ("thm:balance", ``PairwiseBlob.Network.Model.Split.balanced),
   ("thm:balance", ``PairwiseBlob.Network.split_iff_balanced),
   ("thm:balance", ``PairwiseBlob.Network.split_iff_noisy),
   ("thm:generic", ``PairwiseBlob.Network.Gap.margin),
   ("thm:generic", ``PairwiseBlob.Network.gap_generic_affine),
   ("thm:generic", ``PairwiseBlob.Network.gap_generic_internal),
   ("thm:clock", ``PairwiseBlob.Network.split_iff_clock),
   ("thm:clock", ``PairwiseBlob.Network.split_iff_clock_noisy),
   ("prop:search", ``PairwiseBlob.Network.candidate_eq),
   ("prop:search", ``PairwiseBlob.Network.Model.Split.candidate),
   ("prop:search", ``PairwiseBlob.Network.Lower.candidate),
   ("prop:search", ``PairwiseBlob.Network.Model.present),
   ("lem:menus", ``PairwiseBlob.Example.Good.model),
   ("lem:menus", ``PairwiseBlob.Example.rows_eq_data),
   ("thm:binary", ``PairwiseBlob.Example.menus_good),
   ("thm:binary", ``PairwiseBlob.Example.laws_checked),
   ("thm:binary", ``PairwiseBlob.Example.support_checked),
   ("thm:binary", ``PairwiseBlob.Example.star_splits),
   ("thm:binary", ``PairwiseBlob.Example.resolved_splits),
   ("thm:binary", ``PairwiseBlob.Example.mass_checked),
   ("thm:binary", ``PairwiseBlob.Example.masses_equal),
   ("thm:binary", ``PairwiseBlob.Example.binary_collision),
   ("lem:jc", ``PairwiseBlob.transition_mul),
   ("lem:jc", ``PairwiseBlob.path_transition),
   ("lem:jc", ``PairwiseBlob.pair_along_path),
   ("lem:jc", ``PairwiseBlob.pair_mixture),
   ("lem:jc", ``PairwiseBlob.pair_marginals),
   ("lem:jc", ``PairwiseBlob.pair_determinant),
   ("lem:jc", ``PairwiseBlob.logdet_formula),
   ("lem:character", ``PairwiseBlob.jc_increments),
   ("lem:character", ``PairwiseBlob.edge_moment),
   ("lem:character", ``PairwiseBlob.parity_expectation),
   ("prop:pairs", ``PairwiseBlob.cycle_paths_evaluate),
   ("prop:pairs", ``PairwiseBlob.triangle_paths_evaluate),
   ("prop:pairs", ``PairwiseBlob.cycle_parity_evaluate),
   ("prop:pairs", ``PairwiseBlob.triangle_parity_evaluate),
   ("prop:pairs", ``PairwiseBlob.arms_interior),
   ("prop:pairs", ``PairwiseBlob.root_factor),
   ("prop:construction", ``PairwiseBlob.balanced_collision),
   ("prop:construction", ``PairwiseBlob.shape_parameters),
   ("prop:construction", ``PairwiseBlob.pendant_bounds),
   ("prop:construction", ``PairwiseBlob.fourth_order_gap),
   ("prop:minimum", ``PairwiseBlob.cycle_product_gaps),
   ("prop:minimum", ``PairwiseBlob.positive_cycle_unique_minimum),
   ("prop:minimum", ``PairwiseBlob.triangle_no_unique_minimum),
   ("prop:minimum", ``PairwiseBlob.unique_minimum_permutation),
   ("prop:minimum", ``PairwiseBlob.no_cycle_match_nonanomalous),
   ("prop:construction", ``PairwiseBlob.attenuate_pendants),
   ("lem:fixed", ``PairwiseBlob.match_feasible),
   ("lem:fixed", ``PairwiseBlob.feasible_match),
   ("lem:fixed", ``PairwiseBlob.fixed_match_iff),
   ("thm:fixed", ``PairwiseBlob.fixed_criterion),
   ("thm:order", ``PairwiseBlob.order_criterion),
   ("thm:order", ``PairwiseBlob.fixed_examples),
   ("prop:gap", ``PairwiseBlob.fourth_identity),
   ("prop:gap", ``PairwiseBlob.match_fourth_gap),
   ("prop:gap", ``PairwiseBlob.all_order_fourth_gap),
   ("thm:open", ``PairwiseBlob.collision_region_open),
   ("thm:open", ``PairwiseBlob.witness_in_region),
   ("thm:open", ``PairwiseBlob.open_region_collision),
   ("thm:open", ``PairwiseBlob.exact_rational_collision),
   ("cor:observations", ``PairwiseBlob.pairwise_observables_equal),
   ("cor:observations", ``PairwiseBlob.graft_preserves_equality),
   ("cor:observations", ``PairwiseBlob.no_decoder),
   ("cor:observations", ``PairwiseBlob.open_obstruction)]

elab "#verify_triangleregions" : command => do
  let env ← getEnv
  let included : List Name := [`PairwiseBlob, `PairwiseBlob.Algebra, `PairwiseBlob.Balance, `PairwiseBlob.Barrier, `PairwiseBlob.Boundary, `PairwiseBlob.Clock, `PairwiseBlob.Criterion, `PairwiseBlob.Crossing, `PairwiseBlob.Decisions, `PairwiseBlob.Defs, `PairwiseBlob.Disjoint, `PairwiseBlob.Double, `PairwiseBlob.DoubleDefs, `PairwiseBlob.Entry, `PairwiseBlob.ExampleDefs, `PairwiseBlob.Fixed, `PairwiseBlob.Generic, `PairwiseBlob.GenericDefs, `PairwiseBlob.Graph, `PairwiseBlob.GraphDefs, `PairwiseBlob.JC, `PairwiseBlob.JCDefs, `PairwiseBlob.Joined, `PairwiseBlob.JoinedDefs, `PairwiseBlob.Leg, `PairwiseBlob.Main, `PairwiseBlob.Menus, `PairwiseBlob.Obstruction, `PairwiseBlob.Order, `PairwiseBlob.OrderDefs, `PairwiseBlob.Routes, `PairwiseBlob.RoutesDefs, `PairwiseBlob.Selection, `PairwiseBlob.SelectionDefs, `PairwiseBlob.Slide, `PairwiseBlob.SlideDefs, `PairwiseBlob.Trace, `PairwiseBlob.TrekDefs, `PairwiseBlob.Solution]
  let required : List Name := [`PairwiseBlobChallenge.cycle_graph_certificate, `PairwiseBlobChallenge.triangle_graph_certificate, `PairwiseBlobChallenge.joint_graph_certificate, `PairwiseBlobChallenge.literal_path_certificates, `PairwiseBlobChallenge.literal_root_path_certificates, `PairwiseBlobChallenge.joint_path_certificates, `PairwiseBlobChallenge.oriented_root_paths, `PairwiseBlobChallenge.linked_from_triangle, `PairwiseBlobChallenge.linked_from_joint, `PairwiseBlobChallenge.linked_distances, `PairwiseBlobChallenge.linked_profiles, `PairwiseBlobChallenge.split_of_separated, `PairwiseBlobChallenge.balanced, `PairwiseBlobChallenge.split_iff_balanced, `PairwiseBlobChallenge.split_iff_noisy, `PairwiseBlobChallenge.margin, `PairwiseBlobChallenge.gap_generic_affine, `PairwiseBlobChallenge.gap_generic_internal, `PairwiseBlobChallenge.split_iff_clock, `PairwiseBlobChallenge.split_iff_clock_noisy, `PairwiseBlobChallenge.candidate_eq, `PairwiseBlobChallenge.balance_candidate, `PairwiseBlobChallenge.clock_candidate, `PairwiseBlobChallenge.present, `PairwiseBlobChallenge.menu_model, `PairwiseBlobChallenge.rows_eq_data, `PairwiseBlobChallenge.menus_good, `PairwiseBlobChallenge.laws_checked, `PairwiseBlobChallenge.support_checked, `PairwiseBlobChallenge.star_splits, `PairwiseBlobChallenge.resolved_splits, `PairwiseBlobChallenge.mass_checked, `PairwiseBlobChallenge.masses_equal, `PairwiseBlobChallenge.binary_collision, `PairwiseBlobChallenge.transition_mul, `PairwiseBlobChallenge.path_transition, `PairwiseBlobChallenge.pair_along_path, `PairwiseBlobChallenge.pair_mixture, `PairwiseBlobChallenge.pair_marginals, `PairwiseBlobChallenge.pair_determinant, `PairwiseBlobChallenge.logdet_formula, `PairwiseBlobChallenge.jc_increments, `PairwiseBlobChallenge.edge_moment, `PairwiseBlobChallenge.parity_expectation, `PairwiseBlobChallenge.cycle_paths_evaluate, `PairwiseBlobChallenge.triangle_paths_evaluate, `PairwiseBlobChallenge.cycle_parity_evaluate, `PairwiseBlobChallenge.triangle_parity_evaluate, `PairwiseBlobChallenge.arms_interior, `PairwiseBlobChallenge.root_factor, `PairwiseBlobChallenge.balanced_collision, `PairwiseBlobChallenge.shape_parameters, `PairwiseBlobChallenge.pendant_bounds, `PairwiseBlobChallenge.fourth_order_gap, `PairwiseBlobChallenge.cycle_product_gaps, `PairwiseBlobChallenge.positive_cycle_unique_minimum, `PairwiseBlobChallenge.triangle_no_unique_minimum, `PairwiseBlobChallenge.unique_minimum_permutation, `PairwiseBlobChallenge.no_cycle_match_nonanomalous, `PairwiseBlobChallenge.attenuate_pendants, `PairwiseBlobChallenge.match_feasible, `PairwiseBlobChallenge.feasible_match, `PairwiseBlobChallenge.fixed_match_iff, `PairwiseBlobChallenge.fixed_criterion, `PairwiseBlobChallenge.order_criterion, `PairwiseBlobChallenge.fixed_examples, `PairwiseBlobChallenge.fourth_identity, `PairwiseBlobChallenge.match_fourth_gap, `PairwiseBlobChallenge.all_order_fourth_gap, `PairwiseBlobChallenge.collision_region_open, `PairwiseBlobChallenge.witness_in_region, `PairwiseBlobChallenge.open_region_collision, `PairwiseBlobChallenge.exact_rational_collision, `PairwiseBlobChallenge.pairwise_observables_equal, `PairwiseBlobChallenge.graft_preserves_equality, `PairwiseBlobChallenge.no_decoder, `PairwiseBlobChallenge.open_obstruction]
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

#verify_triangleregions
