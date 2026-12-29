module
public meta import Lean
import all HybridConsistency.Channel
import all HybridConsistency.Defs
import all HybridConsistency.Density
import all HybridConsistency.Examples
import all HybridConsistency.Fields
import all HybridConsistency.Global
import all HybridConsistency.Histories
import all HybridConsistency.Main
import all HybridConsistency.Tilt
import all HybridConsistency.WeightRegion
import all HybridConsistency.Weighting
import all HybridConsistency.Solution

open Lean Elab Command

run_cmd do
  let mods : List Name := [`HybridConsistency.Channel, `HybridConsistency.Defs, `HybridConsistency.Density, `HybridConsistency.Examples, `HybridConsistency.Fields, `HybridConsistency.Global, `HybridConsistency.Histories, `HybridConsistency.Main, `HybridConsistency.Tilt, `HybridConsistency.WeightRegion, `HybridConsistency.Weighting, `HybridConsistency.Solution]
  let req : List Name := [`HybridConsistencyChallenge.three_lineage_laplace, `HybridConsistencyChallenge.four_lineage_laplace, `HybridConsistencyChallenge.balanced_history_formula, `HybridConsistencyChallenge.caterpillar_history_formula, `HybridConsistencyChallenge.mass_positive, `HybridConsistencyChallenge.normalized_mass_formula, `HybridConsistencyChallenge.exponential_power_bound, `HybridConsistencyChallenge.tilt_odds_dominates, `HybridConsistencyChallenge.tilt_contrast_dominates, `HybridConsistencyChallenge.tilt_contrast_strict, `HybridConsistencyChallenge.contrast_from_mass, `HybridConsistencyChallenge.channel_is_probability, `HybridConsistencyChallenge.calibrated_gap_formula, `HybridConsistencyChallenge.channel_slope_nonnegative, `HybridConsistencyChallenge.gap_mono, `HybridConsistencyChallenge.hybrid_preserves_support, `HybridConsistencyChallenge.mixture_preserves_support, `HybridConsistencyChallenge.rate_mixture_preserves_support, `HybridConsistencyChallenge.score_scaling, `HybridConsistencyChallenge.mixture_gap_linear, `HybridConsistencyChallenge.hybrid_gap_formula, `HybridConsistencyChallenge.hybrid_gap_formula_second, `HybridConsistencyChallenge.actual_hybrid_preserves_support, `HybridConsistencyChallenge.affine_threshold, `HybridConsistencyChallenge.affine_zero_slope, `HybridConsistencyChallenge.exact_threshold, `HybridConsistencyChallenge.zero_slope_threshold, `HybridConsistencyChallenge.exp_neg_nat_log_two, `HybridConsistencyChallenge.exact_example_parameters, `HybridConsistencyChallenge.strict_rescue_example, `HybridConsistencyChallenge.correlated_rate_reversal, `HybridConsistencyChallenge.finite_assignment_optimal, `HybridConsistencyChallenge.finite_tree_family_optimal, `HybridConsistencyChallenge.margin_stability, `HybridConsistencyChallenge.conditional_contrast_bounds, `HybridConsistencyChallenge.conditional_contrast_antitone, `HybridConsistencyChallenge.short_length_contrast, `HybridConsistencyChallenge.density_positive, `HybridConsistencyChallenge.density_normalization, `HybridConsistencyChallenge.density_calibrated_gap, `HybridConsistencyChallenge.associated_integral_bound, `HybridConsistencyChallenge.antitone_integral_bound, `HybridConsistencyChallenge.antitone_margin_preservation, `HybridConsistencyChallenge.monotone_weight_contrast, `HybridConsistencyChallenge.arbitrary_weight_contrast_floor, `HybridConsistencyChallenge.short_cutoff_contrast_one, `HybridConsistencyChallenge.affine_weighted_integral, `HybridConsistencyChallenge.monotone_length_preserves_support, `HybridConsistencyChallenge.estimated_length_kernel_antitone, `HybridConsistencyChallenge.threshold_quality_realizes, `HybridConsistencyChallenge.lower_contrast_reset_reversal, `HybridConsistencyChallenge.reset_preservation_iff, `HybridConsistencyChallenge.general_contrast_mixture_preservation, `HybridConsistencyChallenge.balanced_path_order, `HybridConsistencyChallenge.caterpillar_path_order, `HybridConsistencyChallenge.ordered_weight_means, `HybridConsistencyChallenge.coupled_contrast, `HybridConsistencyChallenge.general_channel_margin, `HybridConsistencyChallenge.robust_observation_gap, `HybridConsistencyChallenge.exchangeable_reset, `HybridConsistencyChallenge.coordinate_strong_law, `HybridConsistencyChallenge.rate_calibration, `HybridConsistencyChallenge.weighted_rate_reversal, `HybridConsistencyChallenge.rate_gap_formulas, `HybridConsistencyChallenge.variable_rate_margin, `HybridConsistencyChallenge.coherent_observation_gap, `HybridConsistencyChallenge.balanced_double_order]
  let env ← getEnv
  let mut tested : NameSet := {}
  let mut present : NameSet := {}
  for nm in env.header.moduleNames, md in env.header.moduleData do
    if mods.contains nm then
      present := present.insert nm
      for decl in md.constNames do
        unless tested.contains decl do
          tested := tested.insert decl
          let axioms ← liftCoreM <| collectAxioms decl
          for a in axioms do
            unless a == `propext || a == `Classical.choice || a == `Quot.sound do
              throwError m!"{decl} uses {a}"
  for nm in mods do
    unless present.contains nm do throwError m!"missing module {nm}"
  for n in req do
    unless env.contains n do throwError m!"missing declaration {n}"
    let axioms ← liftCoreM <| collectAxioms n
    for a in axioms do
      unless a == `propext || a == `Classical.choice || a == `Quot.sound do
        throwError m!"{n} uses {a}"
  logInfo m!"Checked {tested.size} declarations"
