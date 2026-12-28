module
public meta import Lean.Elab.Command
import all RateThreshold
import all RateThreshold.BalancedCertificate
import all RateThreshold.BalancedMixtures
import all RateThreshold.BalancedModel
import all RateThreshold.BalancedRates
import all RateThreshold.BalancedSeparation
import all RateThreshold.Defs
import all RateThreshold.Event
import all RateThreshold.EventDefs
import all RateThreshold.ForkDefs
import all RateThreshold.GateDefs
import all RateThreshold.High
import all RateThreshold.HighDefs
import all RateThreshold.Main
import all RateThreshold.Mixtures
import all RateThreshold.Model
import all RateThreshold.Obstructions
import all RateThreshold.Phases
import all RateThreshold.Rates
import all RateThreshold.Reset
import all RateThreshold.Residual
import all RateThreshold.Separation
import all RateThreshold.Solution
import all RateThreshold.Zeros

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
  [("prop:criterion", ``RateThreshold.threshold_exact),
   ("prop:criterion", ``RateThreshold.active_gap),
   ("prop:prefix", ``RateThreshold.zero_column),
   ("prop:prefix", ``RateThreshold.zero_extension),
   ("lem:zeros", ``RateThreshold.row_derivative),
   ("lem:zeros", ``RateThreshold.row_shift),
   ("lem:zeros", ``RateThreshold.finite_by_rolle),
   ("lem:zeros", ``RateThreshold.row_zeros),
   ("thm:phases", ``RateThreshold.row_add),
   ("thm:phases", ``RateThreshold.row_mul),
   ("thm:phases", ``RateThreshold.row_sign),
   ("thm:phases", ``RateThreshold.piece_sign),
   ("thm:phases", ``RateThreshold.gate_pieces),
   ("thm:phases", ``RateThreshold.finite_phases),
   ("thm:phases", ``RateThreshold.filter_phases),
   ("thm:quartet", ``RateThreshold.mean_attained),
   ("thm:quartet", ``RateThreshold.sign_test),
   ("thm:quartet", ``RateThreshold.quartet_unique),
   ("lem:reset", ``RateThreshold.total_pairs),
   ("lem:reset", ``RateThreshold.reset_bound),
   ("lem:reset", ``RateThreshold.cutoff),
   ("lem:high", ``RateThreshold.mean_internal),
   ("lem:high", ``RateThreshold.selector_internal),
   ("lem:high", ``RateThreshold.internal_near),
   ("lem:high", ``RateThreshold.five_near),
   ("lem:high", ``RateThreshold.pair_near),
   ("lem:high", ``RateThreshold.six_near),
   ("lem:high", ``RateThreshold.separation_fails),
   ("lem:fork", ``RateThreshold.leaf_pos),
   ("lem:fork", ``RateThreshold.large_split),
   ("thm:failure", ``RateThreshold.high_failure),
   ("prop:mean", ``RateThreshold.sum_near),
   ("prop:mean", ``RateThreshold.residual_near),
   ("prop:mean", ``RateThreshold.only_fraction),
   ("prop:mean", ``RateThreshold.large_obstruction),
   ("prop:mean", ``RateThreshold.ten_percent),
   ("lem:weights", ``RateThreshold.kernel_nonneg),
   ("lem:weights", ``RateThreshold.kernel_row),
   ("lem:weights", ``RateThreshold.joint_swap_left),
   ("lem:weights", ``RateThreshold.joint_swap_right),
   ("lem:weights", ``RateThreshold.kernel_symmetric),
   ("lem:weights", ``RateThreshold.joint_swap_sides),
   ("lem:weights", ``RateThreshold.relabeled_joint_eq),
   ("lem:weights", ``RateThreshold.marginal_missing_left),
   ("lem:weights", ``RateThreshold.marginal_missing_right),
   ("lem:weights", ``RateThreshold.raw_true_formula),
   ("lem:weights", ``RateThreshold.raw_false_formula),
   ("lem:weights", ``RateThreshold.raw_other_false_formula),
   ("lem:weights", ``RateThreshold.triplet_cross_formula),
   ("lem:weights", ``RateThreshold.triplet_same_formula),
   ("lem:weights", ``RateThreshold.raw_pendant_formula),
   ("lem:weights", ``RateThreshold.actual_pendant_formula),
   ("lem:weights", ``RateThreshold.actual_mean_pendant_formula),
   ("lem:weights", ``RateThreshold.quartet_gap),
   ("lem:weights", ``RateThreshold.pendant_positive),
   ("prop:interval", ``RateThreshold.exact_threshold_interval),
   ("thm:uniform", ``RateThreshold.positive_quartic),
   ("thm:uniform", ``RateThreshold.true_endpoint_gap),
   ("thm:uniform", ``RateThreshold.false_endpoint_gap),
   ("thm:uniform", ``RateThreshold.separation),
   ("thm:uniform", ``RateThreshold.separation_correct),
   ("thm:uniform", ``RateThreshold.fidelity_pos),
   ("thm:uniform", ``RateThreshold.fidelity_lt_one),
   ("thm:uniform", ``RateThreshold.fidelity_cube),
   ("thm:uniform", ``RateThreshold.rate_sufficiency),
   ("thm:uniform", ``RateThreshold.fidelity_tendsto_zero),
   ("thm:uniform", ``RateThreshold.saturation_limits),
   ("thm:uniform", ``RateThreshold.uniform_threshold_unique),
   ("thm:uniform", ``RateThreshold.fidelity_derivative),
   ("thm:uniform", ``RateThreshold.true_derivative),
   ("thm:uniform", ``RateThreshold.pendant_derivative),
   ("thm:uniform", ``RateThreshold.uniform_geometry_necessary),
   ("thm:uniform", ``RateThreshold.rate_uniform_iff),
   ("thm:uniform", ``RateThreshold.no_other_percentage),
   ("lem:balanced-weights", ``RateThreshold.balanced_true_formula),
   ("lem:balanced-weights", ``RateThreshold.balanced_false_formulas),
   ("lem:balanced-weights", ``RateThreshold.balanced_actual_pendant_formula),
   ("lem:balanced-weights", ``RateThreshold.balanced_actual_mean_formula),
   ("lem:balanced-weights", ``RateThreshold.balanced_cross_mean_formula),
   ("lem:balanced-weights", ``RateThreshold.balanced_symmetries),
   ("lem:balanced-weights", ``RateThreshold.balanced_mean_le_cross),
   ("lem:balanced-weights", ``RateThreshold.balanced_ordered_pendant),
   ("thm:balanced", ``RateThreshold.balanced_switched_endpoint_gap),
   ("thm:balanced", ``RateThreshold.balanced_cross_separation),
   ("thm:balanced", ``RateThreshold.balanced_switched_separation),
   ("thm:balanced", ``RateThreshold.balanced_ordered_separation),
   ("thm:balanced", ``RateThreshold.balanced_separation),
   ("thm:balanced", ``RateThreshold.fidelity_sixth_power),
   ("thm:balanced", ``RateThreshold.balanced_rate_strict),
   ("thm:balanced", ``RateThreshold.balanced_rate_sufficiency),
   ("thm:balanced", ``RateThreshold.balanced_saturation_limits),
   ("thm:balanced", ``RateThreshold.balanced_threshold_unique),
   ("thm:balanced", ``RateThreshold.balanced_true_derivative),
   ("thm:balanced", ``RateThreshold.balanced_cross_derivative),
   ("thm:balanced", ``RateThreshold.balanced_same_derivative),
   ("thm:balanced", ``RateThreshold.common_min_right_slope),
   ("thm:balanced", ``RateThreshold.balanced_mean_right_slope),
   ("thm:balanced", ``RateThreshold.balanced_geometry_necessary),
   ("thm:balanced", ``RateThreshold.balanced_rate_uniform_iff),
   ("thm:balanced", ``RateThreshold.balanced_percentage_iff),
   ("thm:mixture", ``RateThreshold.finite_mixture_separation),
   ("thm:mixture", ``RateThreshold.finite_mixture_pendant),
   ("thm:balanced-mixture", ``RateThreshold.balanced_mixture_bounds),
   ("thm:balanced-mixture", ``RateThreshold.balanced_finite_mixture_separation),
   ("prop:robust", ``RateThreshold.robust_threshold),
   ("prop:asymmetric", ``RateThreshold.unequal_pendant_obstruction),
   ("prop:asymmetric", ``RateThreshold.unequal_geometry_certificate),
   ("prop:asymmetric", ``RateThreshold.unequal_length_certificate)]

elab "#verify_ratethreshold" : command => do
  let env ← getEnv
  let included : List Name := [`RateThreshold, `RateThreshold.BalancedCertificate, `RateThreshold.BalancedMixtures, `RateThreshold.BalancedModel, `RateThreshold.BalancedRates, `RateThreshold.BalancedSeparation, `RateThreshold.Defs, `RateThreshold.Event, `RateThreshold.EventDefs, `RateThreshold.ForkDefs, `RateThreshold.GateDefs, `RateThreshold.High, `RateThreshold.HighDefs, `RateThreshold.Main, `RateThreshold.Mixtures, `RateThreshold.Model, `RateThreshold.Obstructions, `RateThreshold.Phases, `RateThreshold.Rates, `RateThreshold.Reset, `RateThreshold.Residual, `RateThreshold.Separation, `RateThreshold.Solution, `RateThreshold.Zeros]
  let required : List Name := [`RateThresholdChallenge.threshold_exact, `RateThresholdChallenge.active_gap, `RateThresholdChallenge.zero_column, `RateThresholdChallenge.zero_extension, `RateThresholdChallenge.row_derivative, `RateThresholdChallenge.row_shift, `RateThresholdChallenge.finite_by_rolle, `RateThresholdChallenge.row_zeros, `RateThresholdChallenge.row_add, `RateThresholdChallenge.row_mul, `RateThresholdChallenge.row_sign, `RateThresholdChallenge.piece_sign, `RateThresholdChallenge.gate_pieces, `RateThresholdChallenge.finite_phases, `RateThresholdChallenge.filter_phases, `RateThresholdChallenge.mean_attained, `RateThresholdChallenge.sign_test, `RateThresholdChallenge.quartet_unique, `RateThresholdChallenge.total_pairs, `RateThresholdChallenge.reset_bound, `RateThresholdChallenge.cutoff, `RateThresholdChallenge.mean_internal, `RateThresholdChallenge.selector_internal, `RateThresholdChallenge.internal_near, `RateThresholdChallenge.five_near, `RateThresholdChallenge.pair_near, `RateThresholdChallenge.six_near, `RateThresholdChallenge.separation_fails, `RateThresholdChallenge.leaf_pos, `RateThresholdChallenge.large_split, `RateThresholdChallenge.high_failure, `RateThresholdChallenge.sum_near, `RateThresholdChallenge.residual_near, `RateThresholdChallenge.only_fraction, `RateThresholdChallenge.large_obstruction, `RateThresholdChallenge.ten_percent, `RateThresholdChallenge.kernel_nonneg, `RateThresholdChallenge.kernel_row, `RateThresholdChallenge.joint_swap_left, `RateThresholdChallenge.joint_swap_right, `RateThresholdChallenge.kernel_symmetric, `RateThresholdChallenge.joint_swap_sides, `RateThresholdChallenge.relabeled_joint_eq, `RateThresholdChallenge.marginal_missing_left, `RateThresholdChallenge.marginal_missing_right, `RateThresholdChallenge.raw_true_formula, `RateThresholdChallenge.raw_false_formula, `RateThresholdChallenge.raw_other_false_formula, `RateThresholdChallenge.triplet_cross_formula, `RateThresholdChallenge.triplet_same_formula, `RateThresholdChallenge.raw_pendant_formula, `RateThresholdChallenge.actual_pendant_formula, `RateThresholdChallenge.actual_mean_pendant_formula, `RateThresholdChallenge.quartet_gap, `RateThresholdChallenge.pendant_positive, `RateThresholdChallenge.exact_threshold_interval, `RateThresholdChallenge.positive_quartic, `RateThresholdChallenge.true_endpoint_gap, `RateThresholdChallenge.false_endpoint_gap, `RateThresholdChallenge.separation, `RateThresholdChallenge.separation_correct, `RateThresholdChallenge.fidelity_pos, `RateThresholdChallenge.fidelity_lt_one, `RateThresholdChallenge.fidelity_cube, `RateThresholdChallenge.rate_sufficiency, `RateThresholdChallenge.fidelity_tendsto_zero, `RateThresholdChallenge.saturation_limits, `RateThresholdChallenge.uniform_threshold_unique, `RateThresholdChallenge.fidelity_derivative, `RateThresholdChallenge.true_derivative, `RateThresholdChallenge.pendant_derivative, `RateThresholdChallenge.uniform_geometry_necessary, `RateThresholdChallenge.rate_uniform_iff, `RateThresholdChallenge.no_other_percentage, `RateThresholdChallenge.balanced_true_formula, `RateThresholdChallenge.balanced_false_formulas, `RateThresholdChallenge.balanced_actual_pendant_formula, `RateThresholdChallenge.balanced_actual_mean_formula, `RateThresholdChallenge.balanced_cross_mean_formula, `RateThresholdChallenge.balanced_symmetries, `RateThresholdChallenge.balanced_mean_le_cross, `RateThresholdChallenge.balanced_ordered_pendant, `RateThresholdChallenge.balanced_switched_endpoint_gap, `RateThresholdChallenge.balanced_cross_separation, `RateThresholdChallenge.balanced_switched_separation, `RateThresholdChallenge.balanced_ordered_separation, `RateThresholdChallenge.balanced_separation, `RateThresholdChallenge.fidelity_sixth_power, `RateThresholdChallenge.balanced_rate_strict, `RateThresholdChallenge.balanced_rate_sufficiency, `RateThresholdChallenge.balanced_saturation_limits, `RateThresholdChallenge.balanced_threshold_unique, `RateThresholdChallenge.balanced_true_derivative, `RateThresholdChallenge.balanced_cross_derivative, `RateThresholdChallenge.balanced_same_derivative, `RateThresholdChallenge.common_min_right_slope, `RateThresholdChallenge.balanced_mean_right_slope, `RateThresholdChallenge.balanced_geometry_necessary, `RateThresholdChallenge.balanced_rate_uniform_iff, `RateThresholdChallenge.balanced_percentage_iff, `RateThresholdChallenge.finite_mixture_separation, `RateThresholdChallenge.finite_mixture_pendant, `RateThresholdChallenge.balanced_mixture_bounds, `RateThresholdChallenge.balanced_finite_mixture_separation, `RateThresholdChallenge.robust_threshold, `RateThresholdChallenge.unequal_pendant_obstruction, `RateThresholdChallenge.unequal_geometry_certificate, `RateThresholdChallenge.unequal_length_certificate]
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

#verify_ratethreshold
