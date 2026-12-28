module
public meta import Lean.Elab.Command
import all FastMulRFSCritical.Adverse
import all FastMulRFSCritical.Automaton
import all FastMulRFSCritical.Basic
import all FastMulRFSCritical.Caterpillar
import all FastMulRFSCritical.CladeThree
import all FastMulRFSCritical.CladeTwo
import all FastMulRFSCritical.Classification
import all FastMulRFSCritical.Convolution
import all FastMulRFSCritical.Criterion
import all FastMulRFSCritical.Data
import all FastMulRFSCritical.Daughters
import all FastMulRFSCritical.Defs
import all FastMulRFSCritical.Deviations
import all FastMulRFSCritical.Drift
import all FastMulRFSCritical.Five
import all FastMulRFSCritical.FiveDefs
import all FastMulRFSCritical.FiveDrift
import all FastMulRFSCritical.Flow
import all FastMulRFSCritical.FlowDefs
import all FastMulRFSCritical.Fluctuation
import all FastMulRFSCritical.Gaps
import all FastMulRFSCritical.Influence
import all FastMulRFSCritical.Laws
import all FastMulRFSCritical.Length
import all FastMulRFSCritical.Main
import all FastMulRFSCritical.Moments
import all FastMulRFSCritical.Offclock
import all FastMulRFSCritical.Principal
import all FastMulRFSCritical.Quartet
import all FastMulRFSCritical.Ranked
import all FastMulRFSCritical.Rival
import all FastMulRFSCritical.Size
import all FastMulRFSCritical.Sparse
import all FastMulRFSCritical.SplitThree
import all FastMulRFSCritical.SplitTwo
import all FastMulRFSCritical.StateDefs
import all FastMulRFSCritical.StateLaw
import all FastMulRFSCritical.Thinning
import all FastMulRFSCritical.Trees
import all FastMulRFSCritical.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`FastMulRFSCritical.Adverse, `FastMulRFSCritical.Automaton, `FastMulRFSCritical.Basic, `FastMulRFSCritical.Caterpillar, `FastMulRFSCritical.CladeThree, `FastMulRFSCritical.CladeTwo, `FastMulRFSCritical.Classification, `FastMulRFSCritical.Convolution, `FastMulRFSCritical.Criterion, `FastMulRFSCritical.Data, `FastMulRFSCritical.Daughters, `FastMulRFSCritical.Defs, `FastMulRFSCritical.Deviations, `FastMulRFSCritical.Drift, `FastMulRFSCritical.Five, `FastMulRFSCritical.FiveDefs, `FastMulRFSCritical.FiveDrift, `FastMulRFSCritical.Flow, `FastMulRFSCritical.FlowDefs, `FastMulRFSCritical.Fluctuation, `FastMulRFSCritical.Gaps, `FastMulRFSCritical.Influence, `FastMulRFSCritical.Laws, `FastMulRFSCritical.Length, `FastMulRFSCritical.Main, `FastMulRFSCritical.Moments, `FastMulRFSCritical.Offclock, `FastMulRFSCritical.Principal, `FastMulRFSCritical.Quartet, `FastMulRFSCritical.Ranked, `FastMulRFSCritical.Rival, `FastMulRFSCritical.Size, `FastMulRFSCritical.Sparse, `FastMulRFSCritical.SplitThree, `FastMulRFSCritical.SplitTwo, `FastMulRFSCritical.StateDefs, `FastMulRFSCritical.StateLaw, `FastMulRFSCritical.Thinning, `FastMulRFSCritical.Trees, `FastMulRFSCritical.Solution]
  let required : List Name := [`FastMulRFSCriticalChallenge.quartet_gate_adverse_limit, `FastMulRFSCriticalChallenge.complete_gate_adverse_limit, `FastMulRFSCriticalChallenge.adverse_ratio_error, `FastMulRFSCriticalChallenge.adverse_ratio_relative, `FastMulRFSCriticalChallenge.adverse_ratio_tendsto, `FastMulRFSCriticalChallenge.expanded_gate_adverse_bound, `FastMulRFSCriticalChallenge.expanded_survival_bounds, `FastMulRFSCriticalChallenge.expanded_mass_bounds, `FastMulRFSCriticalChallenge.state_count, `FastMulRFSCriticalChallenge.state_merge, `FastMulRFSCriticalChallenge.state_allowed, `FastMulRFSCriticalChallenge.state_pure, `FastMulRFSCriticalChallenge.state_clade, `FastMulRFSCriticalChallenge.split_test_exact, `FastMulRFSCriticalChallenge.state_forbidden, `FastMulRFSCriticalChallenge.split_test_inclusion, `FastMulRFSCriticalChallenge.consistencyCriterion, `FastMulRFSCriticalChallenge.dominanceExclusion, `FastMulRFSCriticalChallenge.state_mass_total, `FastMulRFSCriticalChallenge.state_convolution, `FastMulRFSCriticalChallenge.convolution_empty, `FastMulRFSCriticalChallenge.convolution_pure, `FastMulRFSCriticalChallenge.convolution_flag, `FastMulRFSCriticalChallenge.convolution_both, `FastMulRFSCriticalChallenge.accepted_flags, `FastMulRFSCriticalChallenge.split_mass_inclusion, `FastMulRFSCriticalChallenge.strictConsistency, `FastMulRFSCriticalChallenge.tieObstruction, `FastMulRFSCriticalChallenge.rootDominance, `FastMulRFSCriticalChallenge.reversalBound, `FastMulRFSCriticalChallenge.exclusionBound, `FastMulRFSCriticalChallenge.exclusion, `FastMulRFSCriticalChallenge.ungated_score_lower, `FastMulRFSCriticalChallenge.complete_score_lower, `FastMulRFSCriticalChallenge.expanded_score_lower, `FastMulRFSCriticalChallenge.five_candidate_split_sets, `FastMulRFSCriticalChallenge.five_candidate_one_split, `FastMulRFSCriticalChallenge.five_score_difference_bounds, `FastMulRFSCriticalChallenge.five_without_outgroup, `FastMulRFSCriticalChallenge.five_partial_split_histograms, `FastMulRFSCriticalChallenge.five_partial_permutation, `FastMulRFSCriticalChallenge.five_yule_four_counts, `FastMulRFSCriticalChallenge.five_signal, `FastMulRFSCriticalChallenge.five_size_bounds, `FastMulRFSCriticalChallenge.five_score_lower, `FastMulRFSCriticalChallenge.five_expanded_mass_bound, `FastMulRFSCriticalChallenge.five_expanded_gate_bound, `FastMulRFSCriticalChallenge.flow_time_derivative, `FastMulRFSCriticalChallenge.flow_time_nonneg, `FastMulRFSCriticalChallenge.flow_pgf_derivative, `FastMulRFSCriticalChallenge.flow_jac_derivative, `FastMulRFSCriticalChallenge.flow_side_formula, `FastMulRFSCriticalChallenge.flow_primitive_derivative, `FastMulRFSCriticalChallenge.mixed_flow_derivative, `FastMulRFSCriticalChallenge.mixed_integral_derivative, `FastMulRFSCriticalChallenge.flow_initial, `FastMulRFSCriticalChallenge.fluctuations, `FastMulRFSCriticalChallenge.sparseBound, `FastMulRFSCriticalChallenge.fiveGap, `FastMulRFSCriticalChallenge.sevenGap, `FastMulRFSCriticalChallenge.completeGap, `FastMulRFSCriticalChallenge.secondMoment, `FastMulRFSCriticalChallenge.fourthMoment, `FastMulRFSCriticalChallenge.offclock_positions, `FastMulRFSCriticalChallenge.offclock_retention, `FastMulRFSCriticalChallenge.offclock_lower, `FastMulRFSCriticalChallenge.quartet_mass_control, `FastMulRFSCriticalChallenge.complete_mass_control, `FastMulRFSCriticalChallenge.quartet_gate_error, `FastMulRFSCriticalChallenge.quartet_gate_limit_from_errors, `FastMulRFSCriticalChallenge.complete_gate_error, `FastMulRFSCriticalChallenge.complete_gate_limit_from_errors, `FastMulRFSCriticalChallenge.quartet_mixture, `FastMulRFSCriticalChallenge.quartet_term, `FastMulRFSCriticalChallenge.candidate_split_sets, `FastMulRFSCriticalChallenge.candidate_one_split, `FastMulRFSCriticalChallenge.score_difference_bounds, `FastMulRFSCriticalChallenge.partial_split_histograms, `FastMulRFSCriticalChallenge.yule_six_counts, `FastMulRFSCriticalChallenge.complete_counts, `FastMulRFSCriticalChallenge.yule_six_probabilities, `FastMulRFSCriticalChallenge.six_distinct_signal, `FastMulRFSCriticalChallenge.critical_thinning, `FastMulRFSCriticalChallenge.complete_multiplet_bound, `FastMulRFSCriticalChallenge.complete_multiplet_series, `FastMulRFSCriticalChallenge.positive_score_transfer]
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
