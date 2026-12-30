module
public meta import Lean.Elab.Command
import all WickedForests
import all WickedForests.Anchors
import all WickedForests.Bounds
import all WickedForests.Construction
import all WickedForests.Counting
import all WickedForests.Critical
import all WickedForests.Defs
import all WickedForests.Dominance
import all WickedForests.Expression
import all WickedForests.Finite
import all WickedForests.Grid
import all WickedForests.Inference
import all WickedForests.Interpolation
import all WickedForests.Law
import all WickedForests.Maximum
import all WickedForests.Obstruction
import all WickedForests.Perturbation
import all WickedForests.Pigeonhole
import all WickedForests.Solution
import all WickedForests.Transition
import all WickedForests.Weighted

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
  [("thm:grid", ``WickedForests.Grid.finite_criterion),
   ("thm:criterion", ``WickedForests.joint_criterion),
   ("thm:criterion", ``WickedForests.anomalous_criterion),
   ("thm:criterion", ``WickedForests.universe_exact),
   ("thm:criterion", ``WickedForests.forest_criterion),
   ("thm:criterion", ``WickedForests.exact_maximum),
   ("thm:sum", ``WickedForests.row_count),
   ("thm:sum", ``WickedForests.tail_count),
   ("thm:sum", ``WickedForests.explicit_sum),
   ("lem:transition", ``WickedForests.sequence_initial),
   ("lem:transition", ``WickedForests.sequence_deriv),
   ("lem:transition", ``WickedForests.sequence_positive),
   ("lem:transition", ``WickedForests.finite_edge_value),
   ("lem:transition", ``WickedForests.finite_edge_positive),
   ("lem:transition", ``WickedForests.probability_rows),
   ("lem:block", ``WickedForests.necessary_row),
   ("lem:block", ``WickedForests.mixture_exclusion),
   ("lem:block", ``WickedForests.pair_multiplier),
   ("thm:finite", ``WickedForests.six_upper_check),
   ("thm:finite", ``WickedForests.seven_upper_check),
   ("thm:finite", ``WickedForests.eight_four_cherry_upper_check),
   ("thm:finite", ``WickedForests.paired_unique_check),
   ("thm:finite", ``WickedForests.six_lower_check),
   ("thm:finite", ``WickedForests.six_margin_check),
   ("thm:finite", ``WickedForests.seven_lower_check),
   ("thm:finite", ``WickedForests.eight_lower_check),
   ("thm:finite", ``WickedForests.paired_lower_check),
   ("thm:finite", ``WickedForests.eight_weighted_check),
   ("lem:exchange", ``WickedForests.Comb.exchange),
   ("lem:exchange", ``WickedForests.Comb.score_positive),
   ("lem:exchange", ``WickedForests.Comb.prefix_strict),
   ("lem:exchange", ``WickedForests.Comb.exchange_in_comb),
   ("lem:exchange", ``WickedForests.Comb.bottom_symmetry),
   ("lem:exchange", ``WickedForests.Comb.sorted_unique_min),
   ("lem:exchange", ``WickedForests.Comb.sorted_even_min),
   ("lem:exchange", ``WickedForests.Comb.same_bottom_score),
   ("lem:block", ``WickedForests.Comb.weighted_obstruction),
   ("lem:anchor", ``WickedForests.Anchors.signature_anchors),
   ("lem:anchor", ``WickedForests.Anchors.same_size),
   ("lem:anchor", ``WickedForests.Anchors.overlap_at_event),
   ("lem:anchor", ``WickedForests.Anchors.matching_legal),
   ("lem:anchor", ``WickedForests.Anchors.transfer),
   ("lem:anchor", ``WickedForests.Anchors.history_count_le),
   ("thm:unrooted", ``WickedForests.Anchors.spans_root),
   ("thm:packing", ``WickedForests.Anchors.signature_packing),
   ("thm:growth", ``WickedForests.gap_stability),
   ("cor:scale", ``WickedForests.growth_bounds),
   ("cor:scale", ``WickedForests.growth_rate),
   ("thm:recovery", ``WickedForests.cherry_separation),
   ("thm:recovery", ``WickedForests.mutual_best),
   ("thm:recovery", ``WickedForests.comparison_budget),
   ("thm:minimax", ``WickedForests.swap_information),
   ("thm:minimax", ``WickedForests.fano_transfer),
   ("thm:minimax", ``WickedForests.confidence_floor),
   ("thm:grid", ``WickedForests.Grid.Proofs.finite_criterion),
   ("thm:criterion", ``WickedForests.Proofs.joint_criterion),
   ("thm:criterion", ``WickedForests.Proofs.anomalous_criterion),
   ("thm:criterion", ``WickedForests.Proofs.universe_exact),
   ("thm:criterion", ``WickedForests.Proofs.forest_criterion),
   ("thm:criterion", ``WickedForests.Proofs.exact_maximum),
   ("thm:sum", ``WickedForests.Proofs.row_count),
   ("thm:sum", ``WickedForests.Proofs.tail_count),
   ("thm:sum", ``WickedForests.Proofs.explicit_sum),
   ("lem:transition", ``WickedForests.Proofs.sequence_initial),
   ("lem:transition", ``WickedForests.Proofs.sequence_deriv),
   ("lem:transition", ``WickedForests.Proofs.sequence_positive),
   ("lem:transition", ``WickedForests.Proofs.finite_edge_value),
   ("lem:transition", ``WickedForests.Proofs.finite_edge_positive),
   ("lem:transition", ``WickedForests.Proofs.probability_rows),
   ("lem:block", ``WickedForests.Proofs.necessary_row),
   ("lem:block", ``WickedForests.Proofs.mixture_exclusion),
   ("lem:block", ``WickedForests.Proofs.pair_multiplier),
   ("thm:finite", ``WickedForests.Proofs.six_upper_check),
   ("thm:finite", ``WickedForests.Proofs.seven_upper_check),
   ("thm:finite", ``WickedForests.Proofs.eight_four_cherry_upper_check),
   ("thm:finite", ``WickedForests.Proofs.paired_unique_check),
   ("thm:finite", ``WickedForests.Proofs.six_lower_check),
   ("thm:finite", ``WickedForests.Proofs.six_margin_check),
   ("thm:finite", ``WickedForests.Proofs.seven_lower_check),
   ("thm:finite", ``WickedForests.Proofs.eight_lower_check),
   ("thm:finite", ``WickedForests.Proofs.paired_lower_check),
   ("thm:finite", ``WickedForests.Proofs.eight_weighted_check),
   ("lem:exchange", ``WickedForests.Comb.Proofs.exchange),
   ("lem:exchange", ``WickedForests.Comb.Proofs.score_positive),
   ("lem:exchange", ``WickedForests.Comb.Proofs.prefix_strict),
   ("lem:exchange", ``WickedForests.Comb.Proofs.exchange_in_comb),
   ("lem:exchange", ``WickedForests.Comb.Proofs.bottom_symmetry),
   ("lem:exchange", ``WickedForests.Comb.Proofs.sorted_unique_min),
   ("lem:exchange", ``WickedForests.Comb.Proofs.sorted_even_min),
   ("lem:exchange", ``WickedForests.Comb.Proofs.same_bottom_score),
   ("lem:block", ``WickedForests.Comb.Proofs.weighted_obstruction),
   ("lem:anchor", ``WickedForests.Anchors.Proofs.signature_anchors),
   ("lem:anchor", ``WickedForests.Anchors.Proofs.same_size),
   ("lem:anchor", ``WickedForests.Anchors.Proofs.overlap_at_event),
   ("lem:anchor", ``WickedForests.Anchors.Proofs.matching_legal),
   ("lem:anchor", ``WickedForests.Anchors.Proofs.transfer),
   ("lem:anchor", ``WickedForests.Anchors.Proofs.history_count_le),
   ("thm:unrooted", ``WickedForests.Anchors.Proofs.spans_root),
   ("thm:packing", ``WickedForests.Anchors.Proofs.signature_packing),
   ("thm:growth", ``WickedForests.Proofs.gap_stability),
   ("cor:scale", ``WickedForests.Proofs.growth_bounds),
   ("cor:scale", ``WickedForests.Proofs.growth_rate),
   ("thm:recovery", ``WickedForests.Proofs.cherry_separation),
   ("thm:recovery", ``WickedForests.Proofs.mutual_best),
   ("thm:recovery", ``WickedForests.Proofs.comparison_budget),
   ("thm:minimax", ``WickedForests.Proofs.swap_information),
   ("thm:minimax", ``WickedForests.Proofs.fano_transfer),
   ("thm:minimax", ``WickedForests.Proofs.confidence_floor),
   ("thm:grid", ``WickedForests.Grid.product_gap),
   ("thm:grid", ``WickedForests.Grid.ranked_gradient),
   ("thm:grid", ``WickedForests.Grid.jet_relation),
   ("thm:grid", ``WickedForests.Grid.relation),
   ("thm:grid", ``WickedForests.Grid.grid_zero),
   ("thm:grid", ``WickedForests.Grid.perturbed_max),
   ("thm:grid", ``WickedForests.Grid.dominance),
   ("thm:grid", ``WickedForests.Grid.separate),
   ("thm:grid", ``WickedForests.Grid.loss),
   ("thm:grid", ``WickedForests.Grid.grid_round),
   ("thm:grid", ``WickedForests.Grid.integer_sign),
   ("thm:grid", ``WickedForests.Grid.Form.homogenize),
   ("lem:transition", ``WickedForests.factor_profiles),
   ("lem:transition", ``WickedForests.factors_nonnegative),
   ("lem:transition", ``WickedForests.rates_unique),
   ("thm:criterion", ``WickedForests.lengths_iff),
   ("thm:criterion", ``WickedForests.signs),
   ("thm:criterion", ``WickedForests.maximum_spec),
   ("thm:criterion", ``WickedForests.enumerate),
   ("thm:criterion", ``WickedForests.Expr.clear_value),
   ("thm:sum", ``WickedForests.count_iff),
   ("thm:sum", ``WickedForests.total_eq)]

elab "#audit_wicked" : command => do
  let env ← getEnv
  let included : List Name := [`WickedForests, `WickedForests.Anchors, `WickedForests.Bounds, `WickedForests.Construction, `WickedForests.Counting, `WickedForests.Critical, `WickedForests.Defs, `WickedForests.Dominance, `WickedForests.Expression, `WickedForests.Finite, `WickedForests.Grid, `WickedForests.Inference, `WickedForests.Interpolation, `WickedForests.Law, `WickedForests.Maximum, `WickedForests.Obstruction, `WickedForests.Perturbation, `WickedForests.Pigeonhole, `WickedForests.Solution, `WickedForests.Transition, `WickedForests.Weighted]
  let required : List Name := [`WickedForests.Grid.finite_criterion, `WickedForests.joint_criterion, `WickedForests.anomalous_criterion, `WickedForests.universe_exact, `WickedForests.forest_criterion, `WickedForests.exact_maximum, `WickedForests.row_count, `WickedForests.tail_count, `WickedForests.explicit_sum, `WickedForests.sequence_initial, `WickedForests.sequence_deriv, `WickedForests.sequence_positive, `WickedForests.finite_edge_value, `WickedForests.finite_edge_positive, `WickedForests.probability_rows, `WickedForests.necessary_row, `WickedForests.mixture_exclusion, `WickedForests.pair_multiplier, `WickedForests.six_upper_check, `WickedForests.seven_upper_check, `WickedForests.eight_four_cherry_upper_check, `WickedForests.paired_unique_check, `WickedForests.six_lower_check, `WickedForests.six_margin_check, `WickedForests.seven_lower_check, `WickedForests.eight_lower_check, `WickedForests.paired_lower_check, `WickedForests.eight_weighted_check, `WickedForests.Comb.exchange, `WickedForests.Comb.score_positive, `WickedForests.Comb.prefix_strict, `WickedForests.Comb.exchange_in_comb, `WickedForests.Comb.bottom_symmetry, `WickedForests.Comb.sorted_unique_min, `WickedForests.Comb.sorted_even_min, `WickedForests.Comb.same_bottom_score, `WickedForests.Comb.weighted_obstruction, `WickedForests.Anchors.signature_anchors, `WickedForests.Anchors.same_size, `WickedForests.Anchors.overlap_at_event, `WickedForests.Anchors.matching_legal, `WickedForests.Anchors.transfer, `WickedForests.Anchors.history_count_le, `WickedForests.Anchors.spans_root, `WickedForests.Anchors.signature_packing, `WickedForests.gap_stability, `WickedForests.growth_bounds, `WickedForests.growth_rate, `WickedForests.cherry_separation, `WickedForests.mutual_best, `WickedForests.comparison_budget, `WickedForests.swap_information, `WickedForests.fano_transfer, `WickedForests.confidence_floor]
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

#audit_wicked
