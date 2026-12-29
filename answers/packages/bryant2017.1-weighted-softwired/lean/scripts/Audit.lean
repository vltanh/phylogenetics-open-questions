module
public meta import Lean.Elab.Command
import all WeightedSoftwired
import all WeightedSoftwired.Aggregation
import all WeightedSoftwired.Attainment
import all WeightedSoftwired.Cover
import all WeightedSoftwired.Defs
import all WeightedSoftwired.Example
import all WeightedSoftwired.Extreme
import all WeightedSoftwired.Main
import all WeightedSoftwired.Network
import all WeightedSoftwired.Profile
import all WeightedSoftwired.Reversal
import all WeightedSoftwired.Routes
import all WeightedSoftwired.Scaling
import all WeightedSoftwired.Shared
import all WeightedSoftwired.Synthesis
import all WeightedSoftwired.TreeDefs
import all WeightedSoftwired.Solution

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
  [("lem:channel", ``WeightedSoftwired.rate_coordinates),
   ("lem:channel", ``WeightedSoftwired.compose_rate),
   ("lem:channel", ``WeightedSoftwired.path_rate),
   ("lem:channel", ``WeightedSoftwired.branch_distribution),
   ("lem:channel", ``WeightedSoftwired.branch_product),
   ("lem:budget", ``WeightedSoftwired.pars_exists),
   ("lem:budget", ``WeightedSoftwired.feasible_shape),
   ("lem:budget", ``WeightedSoftwired.shape_scores),
   ("lem:cover", ``WeightedSoftwired.cover_copy),
   ("lem:cover", ``WeightedSoftwired.cover_reset),
   ("lem:cover", ``WeightedSoftwired.cover_limit),
   ("lem:upper", ``WeightedSoftwired.endpoint_cover),
   ("lem:upper", ``WeightedSoftwired.profile_upper),
   ("thm:tree", ``WeightedSoftwired.splice_rates),
   ("thm:tree", ``WeightedSoftwired.assignment_lower),
   ("thm:tree", ``WeightedSoftwired.tree_profile),
   ("prop:transfer", ``WeightedSoftwired.profile_transfer),
   ("thm:weighted", ``WeightedSoftwired.weighted_order),
   ("thm:weighted", ``WeightedSoftwired.weighted_best_iff),
   ("thm:weighted", ``WeightedSoftwired.weighted_best_exists),
   ("thm:weighted", ``WeightedSoftwired.sequence_identity),
   ("thm:weighted", ``WeightedSoftwired.sequence_selection_optimal),
   ("thm:weighted", ``WeightedSoftwired.sequence_order),
   ("thm:network", ``WeightedSoftwired.network_factors),
   ("thm:network", ``WeightedSoftwired.network_best_iff),
   ("thm:network", ``WeightedSoftwired.alignment_profile),
   ("thm:scaling", ``WeightedSoftwired.additive_forced),
   ("thm:scaling", ``WeightedSoftwired.no_positive_scaling),
   ("thm:scaling", ``WeightedSoftwired.no_multiplicative_scaling),
   ("prop:uniform", ``WeightedSoftwired.uniform_cost),
   ("prop:uniform", ``WeightedSoftwired.uniform_sequence_cost),
   ("prop:example", ``WeightedSoftwired.example_network_shape),
   ("prop:example", ``WeightedSoftwired.example_switching_shape),
   ("prop:example", ``WeightedSoftwired.example_reduced_shape),
   ("prop:example", ``WeightedSoftwired.example_suppression),
   ("prop:example", ``WeightedSoftwired.example_nonisomorphic),
   ("prop:example", ``WeightedSoftwired.example_parsimony_reduction),
   ("prop:example", ``WeightedSoftwired.example_score_table),
   ("prop:example", ``WeightedSoftwired.example_reversal),
   ("prop:example", ``WeightedSoftwired.example_reversal_all_lengths),
   ("thm:reversal", ``WeightedSoftwired.alphabet_invariance),
   ("thm:reversal", ``WeightedSoftwired.coded_table),
   ("thm:reversal", ``WeightedSoftwired.paired_ratio),
   ("thm:reversal", ``WeightedSoftwired.paired_comparison),
   ("thm:reversal", ``WeightedSoftwired.binary_reversal),
   ("prop:routes", ``WeightedSoftwired.witness_routes),
   ("prop:routes", ``WeightedSoftwired.routed_feasible),
   ("prop:routes", ``WeightedSoftwired.routed_sum),
   ("prop:routes", ``WeightedSoftwired.routed_parsimony),
   ("prop:routes", ``WeightedSoftwired.routed_profile),
   ("thm:aggregation", ``WeightedSoftwired.treeWeight_total),
   ("thm:aggregation", ``WeightedSoftwired.aggregation_bound),
   ("thm:aggregation", ``WeightedSoftwired.constant_fibre_sharp),
   ("prop:free", ``WeightedSoftwired.free_weights_collapse),
   ("thm:shared", ``WeightedSoftwired.empirical_normalized),
   ("thm:shared", ``WeightedSoftwired.empirical_ratio),
   ("thm:shared", ``WeightedSoftwired.shared_fit),
   ("thm:shared", ``WeightedSoftwired.shared_penalty),
   ("thm:shared", ``WeightedSoftwired.joint_best),
   ("prop:tally", ``WeightedSoftwired.tally_step),
   ("prop:tally", ``WeightedSoftwired.tally_order)]

elab "#verify_triangleregions" : command => do
  let env ← getEnv
  let included : List Name := [`WeightedSoftwired, `WeightedSoftwired.Aggregation, `WeightedSoftwired.Attainment, `WeightedSoftwired.Cover, `WeightedSoftwired.Defs, `WeightedSoftwired.Example, `WeightedSoftwired.Extreme, `WeightedSoftwired.Main, `WeightedSoftwired.Network, `WeightedSoftwired.Profile, `WeightedSoftwired.Reversal, `WeightedSoftwired.Routes, `WeightedSoftwired.Scaling, `WeightedSoftwired.Shared, `WeightedSoftwired.Synthesis, `WeightedSoftwired.TreeDefs, `WeightedSoftwired.Solution]
  let required : List Name := [`WeightedSoftwiredChallenge.rate_coordinates, `WeightedSoftwiredChallenge.compose_rate, `WeightedSoftwiredChallenge.path_rate, `WeightedSoftwiredChallenge.branch_distribution, `WeightedSoftwiredChallenge.branch_product, `WeightedSoftwiredChallenge.pars_exists, `WeightedSoftwiredChallenge.feasible_shape, `WeightedSoftwiredChallenge.shape_scores, `WeightedSoftwiredChallenge.cover_copy, `WeightedSoftwiredChallenge.cover_reset, `WeightedSoftwiredChallenge.cover_limit, `WeightedSoftwiredChallenge.endpoint_cover, `WeightedSoftwiredChallenge.profile_upper, `WeightedSoftwiredChallenge.splice_rates, `WeightedSoftwiredChallenge.assignment_lower, `WeightedSoftwiredChallenge.tree_profile, `WeightedSoftwiredChallenge.profile_transfer, `WeightedSoftwiredChallenge.weighted_order, `WeightedSoftwiredChallenge.weighted_best_iff, `WeightedSoftwiredChallenge.weighted_best_exists, `WeightedSoftwiredChallenge.sequence_identity, `WeightedSoftwiredChallenge.sequence_selection_optimal, `WeightedSoftwiredChallenge.sequence_order, `WeightedSoftwiredChallenge.network_factors, `WeightedSoftwiredChallenge.network_best_iff, `WeightedSoftwiredChallenge.alignment_profile, `WeightedSoftwiredChallenge.additive_forced, `WeightedSoftwiredChallenge.no_positive_scaling, `WeightedSoftwiredChallenge.no_multiplicative_scaling, `WeightedSoftwiredChallenge.uniform_cost, `WeightedSoftwiredChallenge.uniform_sequence_cost, `WeightedSoftwiredChallenge.example_network_shape, `WeightedSoftwiredChallenge.example_switching_shape, `WeightedSoftwiredChallenge.example_reduced_shape, `WeightedSoftwiredChallenge.example_suppression, `WeightedSoftwiredChallenge.example_nonisomorphic, `WeightedSoftwiredChallenge.example_parsimony_reduction, `WeightedSoftwiredChallenge.example_score_table, `WeightedSoftwiredChallenge.example_reversal, `WeightedSoftwiredChallenge.example_reversal_all_lengths, `WeightedSoftwiredChallenge.alphabet_invariance, `WeightedSoftwiredChallenge.coded_table, `WeightedSoftwiredChallenge.paired_ratio, `WeightedSoftwiredChallenge.paired_comparison, `WeightedSoftwiredChallenge.binary_reversal, `WeightedSoftwiredChallenge.witness_routes, `WeightedSoftwiredChallenge.routed_feasible, `WeightedSoftwiredChallenge.routed_sum, `WeightedSoftwiredChallenge.routed_parsimony, `WeightedSoftwiredChallenge.routed_profile, `WeightedSoftwiredChallenge.treeWeight_total, `WeightedSoftwiredChallenge.aggregation_bound, `WeightedSoftwiredChallenge.constant_fibre_sharp, `WeightedSoftwiredChallenge.free_weights_collapse, `WeightedSoftwiredChallenge.empirical_normalized, `WeightedSoftwiredChallenge.empirical_ratio, `WeightedSoftwiredChallenge.shared_fit, `WeightedSoftwiredChallenge.shared_penalty, `WeightedSoftwiredChallenge.joint_best, `WeightedSoftwiredChallenge.tally_step, `WeightedSoftwiredChallenge.tally_order]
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
