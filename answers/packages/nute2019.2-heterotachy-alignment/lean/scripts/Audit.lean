module
public meta import Lean.Elab.Command
import all HeterotachyAlignment.Block
import all HeterotachyAlignment.Decision
import all HeterotachyAlignment.Defs
import all HeterotachyAlignment.Main
import all HeterotachyAlignment.Metrics
import all HeterotachyAlignment.Odds
import all HeterotachyAlignment.Parity
import all HeterotachyAlignment.Positive
import all HeterotachyAlignment.Profile
import all HeterotachyAlignment.ProfileDefs
import all HeterotachyAlignment.Risk
import all HeterotachyAlignment.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`HeterotachyAlignment.Block, `HeterotachyAlignment.Decision, `HeterotachyAlignment.Defs, `HeterotachyAlignment.Main, `HeterotachyAlignment.Metrics, `HeterotachyAlignment.Odds, `HeterotachyAlignment.Parity, `HeterotachyAlignment.Positive, `HeterotachyAlignment.Profile, `HeterotachyAlignment.ProfileDefs, `HeterotachyAlignment.Risk, `HeterotachyAlignment.Solution]
  let required : List Name := [`HeterotachyAlignmentChallenge.baseline_pos, `HeterotachyAlignmentChallenge.mixed_pos, `HeterotachyAlignmentChallenge.constant_interaction_pos, `HeterotachyAlignmentChallenge.kernel_normalized, `HeterotachyAlignmentChallenge.kernel_stationary, `HeterotachyAlignmentChallenge.emission_singleton, `HeterotachyAlignmentChallenge.baseline_singleton, `HeterotachyAlignmentChallenge.mixed_singleton, `HeterotachyAlignmentChallenge.emission_marginal, `HeterotachyAlignmentChallenge.emission_normalized, `HeterotachyAlignmentChallenge.baseline_marginal, `HeterotachyAlignmentChallenge.mixed_marginal, `HeterotachyAlignmentChallenge.baseline_normalized, `HeterotachyAlignmentChallenge.mixed_normalized, `HeterotachyAlignmentChallenge.singleton_normalized, `HeterotachyAlignmentChallenge.proper_marginals, `HeterotachyAlignmentChallenge.full_interaction, `HeterotachyAlignmentChallenge.fixed_alternatives, `HeterotachyAlignmentChallenge.odds_multiplier, `HeterotachyAlignmentChallenge.constant_posterior_order, `HeterotachyAlignmentChallenge.column_product, `HeterotachyAlignmentChallenge.weighted_regret, `HeterotachyAlignmentChallenge.weighted_regret_lower, `HeterotachyAlignmentChallenge.decoding_reversal_and_loss, `HeterotachyAlignmentChallenge.midpoint_loss, `HeterotachyAlignmentChallenge.decision_threshold, `HeterotachyAlignmentChallenge.pair_weight_prefers_full, `HeterotachyAlignmentChallenge.profile_rates, `HeterotachyAlignmentChallenge.profile_zero_limit, `HeterotachyAlignmentChallenge.profile_frequency, `HeterotachyAlignmentChallenge.profile_balance, `HeterotachyAlignmentChallenge.profile_decay, `HeterotachyAlignmentChallenge.profile_row_formula, `HeterotachyAlignmentChallenge.profile_row_sum, `HeterotachyAlignmentChallenge.profile_row_nonneg, `HeterotachyAlignmentChallenge.profile_stochastic, `HeterotachyAlignmentChallenge.profile_row_composition, `HeterotachyAlignmentChallenge.profile_semigroup, `HeterotachyAlignmentChallenge.profile_identity, `HeterotachyAlignmentChallenge.profile_generator, `HeterotachyAlignmentChallenge.profile_stationary, `HeterotachyAlignmentChallenge.profile_mean_rate, `HeterotachyAlignmentChallenge.profile_mean_positive, `HeterotachyAlignmentChallenge.profile_generator_balance, `HeterotachyAlignmentChallenge.profile_neutral, `HeterotachyAlignmentChallenge.pair_error_range, `HeterotachyAlignmentChallenge.paired_error, `HeterotachyAlignmentChallenge.paired_sample_bound, `HeterotachyAlignmentChallenge.paired_se, `HeterotachyAlignmentChallenge.sister_match, `HeterotachyAlignmentChallenge.block_covariance]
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

#verify_pr
