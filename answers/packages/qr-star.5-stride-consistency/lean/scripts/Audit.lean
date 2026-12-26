module
public meta import Lean.Elab.Command
import all StrideConsistency.Bounds
import all StrideConsistency.Defs
import all StrideConsistency.Disco
import all StrideConsistency.Founders
import all StrideConsistency.History
import all StrideConsistency.Main
import all StrideConsistency.Probability
import all StrideConsistency.Quintets
import all StrideConsistency.Scores
import all StrideConsistency.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`StrideConsistency.Bounds, `StrideConsistency.Defs, `StrideConsistency.Disco, `StrideConsistency.Founders, `StrideConsistency.History, `StrideConsistency.Main, `StrideConsistency.Probability, `StrideConsistency.Quintets, `StrideConsistency.Scores, `StrideConsistency.Solution]
  let required : List Name := [`StrideConsistencyChallenge.noLoss_detected_clade, `StrideConsistencyChallenge.noLoss_sound_calls, `StrideConsistencyChallenge.isolated_duplication_strong, `StrideConsistencyChallenge.root_certificate_edges_iff, `StrideConsistencyChallenge.robust_batch, `StrideConsistencyChallenge.detector_count_bound, `StrideConsistencyChallenge.length_le_time_mul_tips, `StrideConsistencyChallenge.total_count_second_moment, `StrideConsistencyChallenge.poisson_weighted_error, `StrideConsistencyChallenge.integrated_loss_budget, `StrideConsistencyChallenge.pointwise_score_gap, `StrideConsistencyChallenge.positive_loss_expected_gap, `StrideConsistencyChallenge.loss_radius_pos, `StrideConsistencyChallenge.explicit_margin_lower_bound, `StrideConsistencyChallenge.all_roots_error_bound, `StrideConsistencyChallenge.iid_scores_eventually_unique, `StrideConsistencyChallenge.qr_table_true, `StrideConsistencyChallenge.qr_table_wrong, `StrideConsistencyChallenge.qr_table_size, `StrideConsistencyChallenge.qr_profile_total, `StrideConsistencyChallenge.qr_forced_cherry, `StrideConsistencyChallenge.qr_caterpillar_rival, `StrideConsistencyChallenge.qr_strict_failure, `StrideConsistencyChallenge.qr_rival_sum, `StrideConsistencyChallenge.qr_upper, `StrideConsistencyChallenge.qr_nonnegative, `StrideConsistencyChallenge.qr_lower, `StrideConsistencyChallenge.qr_rising, `StrideConsistencyChallenge.qr_falling, `StrideConsistencyChallenge.qr_raw_upper, `StrideConsistencyChallenge.qr_clean_lower, `StrideConsistencyChallenge.qr_envelope, `StrideConsistencyChallenge.qr_product, `StrideConsistencyChallenge.qr_normalized, `StrideConsistencyChallenge.qr_separation, `StrideConsistencyChallenge.qr_beaten, `StrideConsistencyChallenge.qr_rescale, `StrideConsistencyChallenge.qr_rate_gap, `StrideConsistencyChallenge.qr_eventual_unique]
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
