module
public meta import Lean.Elab.Command
import all ClusterCuts.Basic
import all ClusterCuts.Bernoulli
import all ClusterCuts.BernoulliBase
import all ClusterCuts.Between
import all ClusterCuts.BlockDefs
import all ClusterCuts.Boundary
import all ClusterCuts.CC
import all ClusterCuts.Calibration
import all ClusterCuts.CalibrationDefs
import all ClusterCuts.CrossLimit
import all ClusterCuts.Decouple
import all ClusterCuts.Defs
import all ClusterCuts.Degree
import all ClusterCuts.ER
import all ClusterCuts.HighProb
import all ClusterCuts.Interior
import all ClusterCuts.Internal
import all ClusterCuts.NetDefs
import all ClusterCuts.Pair
import all ClusterCuts.Quotient
import all ClusterCuts.QuotientBase
import all ClusterCuts.QuotientCriterion
import all ClusterCuts.QuotientGeneral
import all ClusterCuts.QuotientGeneralDefs
import all ClusterCuts.QuotientRun
import all ClusterCuts.QuotientTie
import all ClusterCuts.Recovery
import all ClusterCuts.Rounded
import all ClusterCuts.SBM
import all ClusterCuts.Sharp
import all ClusterCuts.SumCuts
import all ClusterCuts.TailRatio
import all ClusterCuts.Window
import all ClusterCuts.Main
import all ClusterCuts.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ClusterCuts.Basic, `ClusterCuts.Bernoulli, `ClusterCuts.BernoulliBase, `ClusterCuts.Between, `ClusterCuts.BlockDefs, `ClusterCuts.Boundary, `ClusterCuts.CC, `ClusterCuts.Calibration, `ClusterCuts.CalibrationDefs, `ClusterCuts.CrossLimit, `ClusterCuts.Decouple, `ClusterCuts.Defs, `ClusterCuts.Degree, `ClusterCuts.ER, `ClusterCuts.HighProb, `ClusterCuts.Interior, `ClusterCuts.Internal, `ClusterCuts.NetDefs, `ClusterCuts.Pair, `ClusterCuts.Quotient, `ClusterCuts.QuotientBase, `ClusterCuts.QuotientCriterion, `ClusterCuts.QuotientGeneral, `ClusterCuts.QuotientGeneralDefs, `ClusterCuts.QuotientRun, `ClusterCuts.QuotientTie, `ClusterCuts.Recovery, `ClusterCuts.Rounded, `ClusterCuts.SBM, `ClusterCuts.Sharp, `ClusterCuts.SumCuts, `ClusterCuts.TailRatio, `ClusterCuts.Window, `ClusterCuts.Main, `ClusterCuts.Solution]
  let required : List Name := [`ClusterCutsChallenge.threshold_cut_output, `ClusterCutsChallenge.fixed_cut_output, `ClusterCutsChallenge.ari_change, `ClusterCutsChallenge.ari_refinement, `ClusterCutsChallenge.schedule_independent, `ClusterCutsChallenge.rounded_mean, `ClusterCutsChallenge.er_rounded_boundary, `ClusterCutsChallenge.robust_zero_iff_preconnected, `ClusterCutsChallenge.cc_degree_choice, `ClusterCutsChallenge.er_threshold_mono, `ClusterCutsChallenge.er_cc_threshold, `ClusterCutsChallenge.er_cc_subcritical, `ClusterCutsChallenge.er_cc_probability, `ClusterCutsChallenge.er_preconnected_limit, `ClusterCutsChallenge.uniform_selection_le, `ClusterCutsChallenge.rank_valid, `ClusterCutsChallenge.fixed_count_selection_le, `ClusterCutsChallenge.fixed_count_law, `ClusterCutsChallenge.homogeneous_selection_le, `ClusterCutsChallenge.splitScore_zero_iff, `ClusterCutsChallenge.splitScore_le_one_iff, `ClusterCutsChallenge.calibrated_cc_iff, `ClusterCutsChallenge.calibrated_wcc_iff, `ClusterCutsChallenge.calibrated_split_iff, `ClusterCutsChallenge.calibrated_fixed_count_le, `ClusterCutsChallenge.calibrated_false_split_le, `ClusterCutsChallenge.log10_false_split_le, `ClusterCutsChallenge.bin_log_limit, `ClusterCutsChallenge.degree_decoupling, `ClusterCutsChallenge.degree_order, `ClusterCutsChallenge.degree_upper, `ClusterCutsChallenge.degree_lower, `ClusterCutsChallenge.degree_critical, `ClusterCutsChallenge.degree_window_order, `ClusterCutsChallenge.er_cut_threshold, `ClusterCutsChallenge.er_log_window, `ClusterCutsChallenge.pair_output_iff, `ClusterCutsChallenge.pair_phase, `ClusterCutsChallenge.pair_critical, `ClusterCutsChallenge.pair_selected_phase, `ClusterCutsChallenge.pair_selected_critical, `ClusterCutsChallenge.constant_quotient_iff, `ClusterCutsChallenge.quotient_recovery_iff, `ClusterCutsChallenge.quotient_run_iff, `ClusterCutsChallenge.singleton_output_iff, `ClusterCutsChallenge.constant_singleton_output_iff, `ClusterCutsChallenge.cutWeight_family, `ClusterCutsChallenge.family_run_equivalence, `ClusterCutsChallenge.constant_family_iff, `ClusterCutsChallenge.star_leaf_run, `ClusterCutsChallenge.decimal_threshold_tie, `ClusterCutsChallenge.selected_sbm_phase, `ClusterCutsChallenge.weak_block_failure, `ClusterCutsChallenge.cc_block_phase, `ClusterCutsChallenge.er_rounded, `ClusterCutsChallenge.sbm_quotient_phase, `ClusterCutsChallenge.rounded_tail, `ClusterCutsChallenge.bin_tail_identity, `ClusterCutsChallenge.bin_tail_ratio_bounds, `ClusterCutsChallenge.bin_tail_ratio_of_size, `ClusterCutsChallenge.bin_tail_ratio, `ClusterCutsChallenge.degree_window_upper, `ClusterCutsChallenge.degree_window_lower, `ClusterCutsChallenge.degree_window_boundary]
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
