module
public meta import Lean.Elab.Command
import all DSelection
import all DSelection.Bounds
import all DSelection.BoundsDefs
import all DSelection.Calibration
import all DSelection.Defs
import all DSelection.Directional
import all DSelection.FiniteLoci
import all DSelection.Linked
import all DSelection.LinkedDefs
import all DSelection.Main
import all DSelection.PositionDefs
import all DSelection.Positions
import all DSelection.Process
import all DSelection.ProcessDefs
import all DSelection.Small
import all DSelection.Solution
import all DSelection.Terminal
import all DSelection.Threshold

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
  [("lem:weights", ``DSelection.avg_reweight),
   ("lem:weights", ``DSelection.reweight_law),
   ("lem:weights", ``DSelection.general_reweight),
   ("lem:weights", ``DSelection.any_joint_laws),
   ("lem:weights", ``DSelection.marginal_viability),
   ("lem:weights", ``DSelection.additive_viability),
   ("lem:weights", ``DSelection.selected_change),
   ("lem:weights", ``DSelection.offspring_choices),
   ("thm:response", ``DSelection.transition_law),
   ("thm:response", ``DSelection.history_law),
   ("thm:response", ``DSelection.history_center),
   ("thm:response", ``DSelection.payoff_response),
   ("thm:response", ``DSelection.ratio_response),
   ("thm:response", ``DSelection.conditioning_response),
   ("thm:terminal", ``DSelection.centered_comparison),
   ("thm:terminal", ``DSelection.terminal_response),
   ("lem:upper", ``DSelection.upper_set_test),
   ("lem:upper", ``DSelection.fitness_threshold),
   ("thm:policy", ``DSelection.threshold_policy),
   ("thm:policy", ``DSelection.history_zero),
   ("thm:policy", ``DSelection.threshold_ratio),
   ("thm:policy", ``DSelection.finite_policies),
   ("thm:policy", ``DSelection.optimal_policy),
   ("thm:order", ``DSelection.more_derived),
   ("thm:order", ``DSelection.ratio_bounds),
   ("thm:order", ``DSelection.ratio_monotone),
   ("thm:order", ``DSelection.centered_order),
   ("thm:order", ``DSelection.conditional_monotone),
   ("thm:order", ``DSelection.directional_response),
   ("thm:order", ``DSelection.ratio_uninformative),
   ("thm:order", ``DSelection.conditional_tail_order),
   ("thm:panel", ``DSelection.shares),
   ("thm:panel", ``DSelection.panel_bound),
   ("thm:panel", ``DSelection.sharp_panel),
   ("thm:panel", ``DSelection.attainable_panel),
   ("thm:short", ``DSelection.antisymmetric_average),
   ("thm:short", ``DSelection.tally_bound),
   ("thm:short", ``DSelection.tally_difference),
   ("thm:short", ``DSelection.zero_tally_order),
   ("thm:short", ``DSelection.score_antisymmetric),
   ("thm:short", ``DSelection.full_mask_pair),
   ("thm:short", ``DSelection.paired_marginal),
   ("thm:short", ``DSelection.one_active),
   ("thm:short", ``DSelection.short_panel),
   ("thm:linked", ``DSelection.viability_positive),
   ("thm:linked", ``DSelection.viability_increasing),
   ("thm:linked", ``DSelection.linked_law),
   ("thm:linked", ``DSelection.linked_marginal),
   ("thm:linked", ``DSelection.linked_identities),
   ("thm:linked", ``DSelection.linked_response),
   ("thm:linked", ``DSelection.linked_reversal),
   ("thm:factor", ``DSelection.diploid_frequency),
   ("thm:factor", ``DSelection.scale_invariance),
   ("thm:factor", ``DSelection.pattern_factorization),
   ("thm:factor", ``DSelection.local_contrast),
   ("thm:factor", ``DSelection.ordered_pair_sign),
   ("thm:moments", ``DSelection.finite_spectrum_reduction),
   ("thm:moments", ``DSelection.physical_spectrum_reduction),
   ("thm:moments", ``DSelection.spectrum_moments_pos),
   ("thm:moments", ``DSelection.moments_realized),
   ("thm:moments", ``DSelection.moment_to_locus),
   ("thm:interval", ``DSelection.endpoint_gaps),
   ("thm:interval", ``DSelection.bounds_increasing),
   ("thm:interval", ``DSelection.bounds_decreasing),
   ("thm:interval", ``DSelection.interpolate_endpoints),
   ("thm:interval", ``DSelection.interval_witness),
   ("thm:universal", ``DSelection.spectrum_independent_iff),
   ("thm:universal", ``DSelection.constant_spectrum_iff),
   ("thm:universal", ``DSelection.inverse_odds_correction),
   ("thm:universal", ``DSelection.finite_correction),
   ("thm:dose", ``DSelection.multiplicative_selection),
   ("thm:dose", ``DSelection.tilt_composition),
   ("thm:dose", ``DSelection.cumulative_selection_formula),
   ("thm:dose", ``DSelection.tilt_pattern_ratio),
   ("thm:dose", ``DSelection.dose_contrast),
   ("thm:dose", ``DSelection.finite_dose_ratio),
   ("thm:dose", ``DSelection.two_sided_ratio),
   ("thm:dose", ``DSelection.two_sided_contrast),
   ("thm:dose", ``DSelection.finite_two_sided_ratio),
   ("thm:range", ``DSelection.every_interior_contrast),
   ("thm:range", ``DSelection.attainable_dose),
   ("thm:likelihood", ``DSelection.informative_probability),
   ("thm:likelihood", ``DSelection.word_mass_formula),
   ("thm:likelihood", ``DSelection.ordered_odds),
   ("thm:two", ``DSelection.pair_pattern_difference),
   ("thm:two", ``DSelection.two_sister_three_point_iff),
   ("thm:two", ``DSelection.two_sister_all_frequencies_iff),
   ("thm:two", ``DSelection.two_sister_interior_iff),
   ("thm:two", ``DSelection.pair_pattern_ratio_iff),
   ("thm:two", ``DSelection.two_sister_universal_iff),
   ("thm:finite-law", ``DSelection.selection_trial_valid),
   ("thm:finite-law", ``DSelection.count_table_exact),
   ("thm:finite-law", ``DSelection.count_experiment_normalized),
   ("thm:finite-law", ``DSelection.count_experiment_nonnegative),
   ("thm:finite-law", ``DSelection.count_total_bernoulli),
   ("thm:finite-law", ``DSelection.all_uninformative_probability),
   ("thm:finite-law", ``DSelection.nonempty_conditioning_positive),
   ("thm:finite-law", ``DSelection.conditional_tail_table),
   ("thm:finite-law", ``DSelection.count_generating_function),
   ("thm:finite-mean", ``DSelection.signed_count_step),
   ("thm:finite-mean", ``DSelection.finite_score_identity),
   ("thm:finite-mean", ``DSelection.sampled_mean_formula),
   ("thm:finite-mean", ``DSelection.informative_weight_sum),
   ("thm:finite-mean", ``DSelection.reciprocal_weights_positive),
   ("thm:finite-mean", ``DSelection.leave_one_out_difference),
   ("thm:finite-mean", ``DSelection.bernoulli_order_invariant),
   ("thm:finite-mean", ``DSelection.pairwise_bias_identity),
   ("thm:finite-mean", ``DSelection.concordant_bias_nonnegative),
   ("thm:finite-mean", ``DSelection.local_contrast_difference),
   ("thm:finite-mean", ``DSelection.common_contrast_sample_mean),
   ("thm:finite-mean", ``DSelection.positional_difference),
   ("thm:finite-mean", ``DSelection.position_positive),
   ("thm:finite-mean", ``DSelection.position_total),
   ("thm:finite-mean", ``DSelection.position_mean),
   ("thm:finite-mean", ``DSelection.position_count),
   ("thm:finite-mean", ``DSelection.positional_bias),
   ("thm:reversal", ``DSelection.two_locus_sample_mean),
   ("thm:reversal", ``DSelection.biological_two_locus_formulas),
   ("thm:reversal", ``DSelection.biological_sign_reversal_iff),
   ("thm:reversal", ``DSelection.interior_biological_sign_reversal)]

elab "#verify_dselection" : command => do
  let env ← getEnv
  let included : List Name := [`DSelection, `DSelection.Bounds, `DSelection.BoundsDefs, `DSelection.Calibration, `DSelection.Defs, `DSelection.Directional, `DSelection.FiniteLoci, `DSelection.Linked, `DSelection.LinkedDefs, `DSelection.Main, `DSelection.PositionDefs, `DSelection.Positions, `DSelection.Process, `DSelection.ProcessDefs, `DSelection.Small, `DSelection.Solution, `DSelection.Terminal, `DSelection.Threshold]
  let required : List Name := [`DSelectionChallenge.avg_reweight, `DSelectionChallenge.reweight_law, `DSelectionChallenge.general_reweight, `DSelectionChallenge.any_joint_laws, `DSelectionChallenge.marginal_viability, `DSelectionChallenge.additive_viability, `DSelectionChallenge.selected_change, `DSelectionChallenge.offspring_choices, `DSelectionChallenge.transition_law, `DSelectionChallenge.history_law, `DSelectionChallenge.history_center, `DSelectionChallenge.payoff_response, `DSelectionChallenge.ratio_response, `DSelectionChallenge.conditioning_response, `DSelectionChallenge.centered_comparison, `DSelectionChallenge.terminal_response, `DSelectionChallenge.upper_set_test, `DSelectionChallenge.fitness_threshold, `DSelectionChallenge.threshold_policy, `DSelectionChallenge.history_zero, `DSelectionChallenge.threshold_ratio, `DSelectionChallenge.finite_policies, `DSelectionChallenge.optimal_policy, `DSelectionChallenge.more_derived, `DSelectionChallenge.ratio_bounds, `DSelectionChallenge.ratio_monotone, `DSelectionChallenge.centered_order, `DSelectionChallenge.conditional_monotone, `DSelectionChallenge.directional_response, `DSelectionChallenge.ratio_uninformative, `DSelectionChallenge.conditional_tail_order, `DSelectionChallenge.shares, `DSelectionChallenge.panel_bound, `DSelectionChallenge.sharp_panel, `DSelectionChallenge.attainable_panel, `DSelectionChallenge.antisymmetric_average, `DSelectionChallenge.tally_bound, `DSelectionChallenge.tally_difference, `DSelectionChallenge.zero_tally_order, `DSelectionChallenge.score_antisymmetric, `DSelectionChallenge.full_mask_pair, `DSelectionChallenge.paired_marginal, `DSelectionChallenge.one_active, `DSelectionChallenge.short_panel, `DSelectionChallenge.viability_positive, `DSelectionChallenge.viability_increasing, `DSelectionChallenge.linked_law, `DSelectionChallenge.linked_marginal, `DSelectionChallenge.linked_identities, `DSelectionChallenge.linked_response, `DSelectionChallenge.linked_reversal, `DSelectionChallenge.diploid_frequency, `DSelectionChallenge.scale_invariance, `DSelectionChallenge.pattern_factorization, `DSelectionChallenge.local_contrast, `DSelectionChallenge.ordered_pair_sign, `DSelectionChallenge.finite_spectrum_reduction, `DSelectionChallenge.physical_spectrum_reduction, `DSelectionChallenge.spectrum_moments_pos, `DSelectionChallenge.moments_realized, `DSelectionChallenge.moment_to_locus, `DSelectionChallenge.endpoint_gaps, `DSelectionChallenge.bounds_increasing, `DSelectionChallenge.bounds_decreasing, `DSelectionChallenge.interpolate_endpoints, `DSelectionChallenge.interval_witness, `DSelectionChallenge.spectrum_independent_iff, `DSelectionChallenge.constant_spectrum_iff, `DSelectionChallenge.inverse_odds_correction, `DSelectionChallenge.finite_correction, `DSelectionChallenge.multiplicative_selection, `DSelectionChallenge.tilt_composition, `DSelectionChallenge.cumulative_selection_formula, `DSelectionChallenge.tilt_pattern_ratio, `DSelectionChallenge.dose_contrast, `DSelectionChallenge.finite_dose_ratio, `DSelectionChallenge.two_sided_ratio, `DSelectionChallenge.two_sided_contrast, `DSelectionChallenge.finite_two_sided_ratio, `DSelectionChallenge.every_interior_contrast, `DSelectionChallenge.attainable_dose, `DSelectionChallenge.informative_probability, `DSelectionChallenge.word_mass_formula, `DSelectionChallenge.ordered_odds, `DSelectionChallenge.pair_pattern_difference, `DSelectionChallenge.two_sister_three_point_iff, `DSelectionChallenge.two_sister_all_frequencies_iff, `DSelectionChallenge.two_sister_interior_iff, `DSelectionChallenge.pair_pattern_ratio_iff, `DSelectionChallenge.two_sister_universal_iff, `DSelectionChallenge.selection_trial_valid, `DSelectionChallenge.count_table_exact, `DSelectionChallenge.count_experiment_normalized, `DSelectionChallenge.count_experiment_nonnegative, `DSelectionChallenge.count_total_bernoulli, `DSelectionChallenge.all_uninformative_probability, `DSelectionChallenge.nonempty_conditioning_positive, `DSelectionChallenge.conditional_tail_table, `DSelectionChallenge.count_generating_function, `DSelectionChallenge.signed_count_step, `DSelectionChallenge.finite_score_identity, `DSelectionChallenge.sampled_mean_formula, `DSelectionChallenge.informative_weight_sum, `DSelectionChallenge.reciprocal_weights_positive, `DSelectionChallenge.leave_one_out_difference, `DSelectionChallenge.bernoulli_order_invariant, `DSelectionChallenge.pairwise_bias_identity, `DSelectionChallenge.concordant_bias_nonnegative, `DSelectionChallenge.local_contrast_difference, `DSelectionChallenge.common_contrast_sample_mean, `DSelectionChallenge.positional_difference, `DSelectionChallenge.position_positive, `DSelectionChallenge.position_total, `DSelectionChallenge.position_mean, `DSelectionChallenge.position_count, `DSelectionChallenge.positional_bias, `DSelectionChallenge.two_locus_sample_mean, `DSelectionChallenge.biological_two_locus_formulas, `DSelectionChallenge.biological_sign_reversal_iff, `DSelectionChallenge.interior_biological_sign_reversal]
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

#verify_dselection
