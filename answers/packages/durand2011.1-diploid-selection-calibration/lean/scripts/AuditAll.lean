import Lean.Elab.Command
import DSelection.Defs
import DSelection.FiniteLoci
import DSelection.Main
import DSelection.Solution

open Lean Elab Command

elab "#auditLibrary" : command => do
  let env ← getEnv
  let included : List Name := [
    `DSelection.Defs,
    `DSelection.FiniteLoci,
    `DSelection.Main,
    `DSelection.Solution]
  let required : List Name := [
    `DSelectionChallenge.pattern_factorization,
    `DSelectionChallenge.local_contrast,
    `DSelectionChallenge.finite_spectrum_reduction,
    `DSelectionChallenge.physical_spectrum_reduction,
    `DSelectionChallenge.spectrum_moments_pos,
    `DSelectionChallenge.endpoint_gaps,
    `DSelectionChallenge.bounds_increasing,
    `DSelectionChallenge.bounds_decreasing,
    `DSelectionChallenge.interpolate_endpoints,
    `DSelectionChallenge.moments_realized,
    `DSelectionChallenge.moment_to_locus,
    `DSelectionChallenge.spectrum_independent_iff,
    `DSelectionChallenge.constant_spectrum_iff,
    `DSelectionChallenge.inverse_odds_correction,
    `DSelectionChallenge.finite_correction,
    `DSelectionChallenge.multiplicative_selection,
    `DSelectionChallenge.tilt_composition,
    `DSelectionChallenge.cumulative_selection_formula,
    `DSelectionChallenge.tilt_pattern_ratio,
    `DSelectionChallenge.dose_contrast,
    `DSelectionChallenge.finite_dose_ratio,
    `DSelectionChallenge.two_sided_ratio,
    `DSelectionChallenge.two_sided_contrast,
    `DSelectionChallenge.finite_two_sided_ratio,
    `DSelectionChallenge.every_interior_contrast,
    `DSelectionChallenge.informative_probability,
    `DSelectionChallenge.word_mass_formula,
    `DSelectionChallenge.pair_pattern_difference,
    `DSelectionChallenge.two_sister_three_point_iff,
    `DSelectionChallenge.two_sister_all_frequencies_iff,
    `DSelectionChallenge.two_sister_interior_iff,
    `DSelectionChallenge.pair_pattern_ratio_iff,
    `DSelectionChallenge.two_sister_universal_iff,
    `DSelectionChallenge.selection_trial_valid,
    `DSelectionChallenge.count_table_exact,
    `DSelectionChallenge.count_experiment_normalized,
    `DSelectionChallenge.count_experiment_nonnegative,
    `DSelectionChallenge.count_total_bernoulli,
    `DSelectionChallenge.all_uninformative_probability,
    `DSelectionChallenge.nonempty_conditioning_positive,
    `DSelectionChallenge.conditional_tail_table,
    `DSelectionChallenge.count_generating_function,
    `DSelectionChallenge.finite_score_identity,
    `DSelectionChallenge.signed_count_step,
    `DSelectionChallenge.sampled_mean_formula,
    `DSelectionChallenge.informative_weight_sum,
    `DSelectionChallenge.reciprocal_weights_positive,
    `DSelectionChallenge.leave_one_out_difference,
    `DSelectionChallenge.bernoulli_order_invariant,
    `DSelectionChallenge.pairwise_bias_identity,
    `DSelectionChallenge.concordant_bias_nonnegative,
    `DSelectionChallenge.local_contrast_difference,
    `DSelectionChallenge.common_contrast_sample_mean,
    `DSelectionChallenge.two_locus_sample_mean,
    `DSelectionChallenge.biological_two_locus_formulas,
    `DSelectionChallenge.biological_sign_reversal_iff,
    `DSelectionChallenge.interior_biological_sign_reversal]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#auditLibrary
