module
public meta import Lean.Elab.Command
import all VoteWeights.Basic
import all VoteWeights.Bernoulli
import all VoteWeights.BernoulliBase
import all VoteWeights.BridgeVote
import all VoteWeights.BridgeVoteDefs
import all VoteWeights.Calibration
import all VoteWeights.Chain
import all VoteWeights.ChainDefs
import all VoteWeights.CrossLimit
import all VoteWeights.Cuts
import all VoteWeights.CutsCross
import all VoteWeights.CutsDegree
import all VoteWeights.CutsMask
import all VoteWeights.CutsTie
import all VoteWeights.Defs
import all VoteWeights.Degree
import all VoteWeights.Failure
import all VoteWeights.Limits
import all VoteWeights.Marginal
import all VoteWeights.MaskRule
import all VoteWeights.Multiple
import all VoteWeights.NetDefs
import all VoteWeights.Phase
import all VoteWeights.Recovery
import all VoteWeights.RecoveryDefs
import all VoteWeights.Selection
import all VoteWeights.SelectionWalk
import all VoteWeights.Singleton
import all VoteWeights.SumCuts
import all VoteWeights.Main
import all VoteWeights.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`VoteWeights.Basic, `VoteWeights.Bernoulli, `VoteWeights.BernoulliBase, `VoteWeights.BridgeVote, `VoteWeights.BridgeVoteDefs, `VoteWeights.Calibration, `VoteWeights.Chain, `VoteWeights.ChainDefs, `VoteWeights.CrossLimit, `VoteWeights.Cuts, `VoteWeights.CutsCross, `VoteWeights.CutsDegree, `VoteWeights.CutsMask, `VoteWeights.CutsTie, `VoteWeights.Defs, `VoteWeights.Degree, `VoteWeights.Failure, `VoteWeights.Limits, `VoteWeights.Marginal, `VoteWeights.MaskRule, `VoteWeights.Multiple, `VoteWeights.NetDefs, `VoteWeights.Phase, `VoteWeights.Recovery, `VoteWeights.RecoveryDefs, `VoteWeights.Selection, `VoteWeights.SelectionWalk, `VoteWeights.Singleton, `VoteWeights.SumCuts, `VoteWeights.Main, `VoteWeights.Solution]
  let required : List Name := [`VoteWeightsChallenge.unweighted_two_voters, `VoteWeightsChallenge.posterior_edge_odds, `VoteWeightsChallenge.agreement_factorization, `VoteWeightsChallenge.cross_mask_count, `VoteWeightsChallenge.vote_mean, `VoteWeightsChallenge.pair_recovery, `VoteWeightsChallenge.balanced_pair_law, `VoteWeightsChallenge.unbalanced_recovery, `VoteWeightsChallenge.weightedCVC_majority, `VoteWeightsChallenge.weightedCVC_first, `VoteWeightsChallenge.weightedCVC_second, `VoteWeightsChallenge.trialMass_nonneg, `VoteWeightsChallenge.score_bound, `VoteWeightsChallenge.trialMass_sum, `VoteWeightsChallenge.goodVote_mass, `VoteWeightsChallenge.majorityVote_mass, `VoteWeightsChallenge.goodVote_score, `VoteWeightsChallenge.score_mean, `VoteWeightsChallenge.voteMass_sum, `VoteWeightsChallenge.voteMass_nonneg, `VoteWeightsChallenge.vote_abs_mean, `VoteWeightsChallenge.posterior_edge_odds_supported, `VoteWeightsChallenge.posterior_logistic, `VoteWeightsChallenge.posterior_optimal, `VoteWeightsChallenge.all_abstain_excluded, `VoteWeightsChallenge.oriented_anchor_recovery, `VoteWeightsChallenge.unbalanced_calibration, `VoteWeightsChallenge.balanced_pair_example, `VoteWeightsChallenge.vote_fraction_example, `VoteWeightsChallenge.chain_partition_iff, `VoteWeightsChallenge.chain_singleton_iff, `VoteWeightsChallenge.chain_vote_bridge, `VoteWeightsChallenge.chain_vote_internal, `VoteWeightsChallenge.chain_vote_full_internal, `VoteWeightsChallenge.chain_weighted_graph, `VoteWeightsChallenge.chain_voted_graph, `VoteWeightsChallenge.bin_log_limit, `VoteWeightsChallenge.wcc_exists, `VoteWeightsChallenge.wcc_unique_of_cuts, `VoteWeightsChallenge.degree_order, `VoteWeightsChallenge.degree_upper, `VoteWeightsChallenge.degree_lower, `VoteWeightsChallenge.degree_critical, `VoteWeightsChallenge.total_mass, `VoteWeightsChallenge.tilted_recovery, `VoteWeightsChallenge.bridge_marginal, `VoteWeightsChallenge.majority_accuracy, `VoteWeightsChallenge.weighted_accuracy, `VoteWeightsChallenge.recovery_upper, `VoteWeightsChallenge.recovery_limit, `VoteWeightsChallenge.relative_recovery, `VoteWeightsChallenge.strict_pair, `VoteWeightsChallenge.strict_mask, `VoteWeightsChallenge.cvc_wcc_phase, `VoteWeightsChallenge.selected_wcc_phase, `VoteWeightsChallenge.choose_from_votes, `VoteWeightsChallenge.majority_recovery, `VoteWeightsChallenge.weighted_recovery, `VoteWeightsChallenge.strict_recovery_gain, `VoteWeightsChallenge.selection_all, `VoteWeightsChallenge.selection_lower, `VoteWeightsChallenge.selection_error, `VoteWeightsChallenge.selection_tilt, `VoteWeightsChallenge.exact_recovery_gain, `VoteWeightsChallenge.exact_recovery_loss, `VoteWeightsChallenge.empty_chain_recovery]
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
