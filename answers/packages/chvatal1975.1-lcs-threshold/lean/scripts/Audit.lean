module
public meta import Lean.Elab.Command
import all LCSThreshold.Blocks
import all LCSThreshold.Cube
import all LCSThreshold.Defs
import all LCSThreshold.Diagonal
import all LCSThreshold.Drift
import all LCSThreshold.Exact
import all LCSThreshold.Fold
import all LCSThreshold.Grid
import all LCSThreshold.Limit
import all LCSThreshold.Local
import all LCSThreshold.Main
import all LCSThreshold.Move
import all LCSThreshold.Repeat
import all LCSThreshold.Rules
import all LCSThreshold.Tail
import all LCSThreshold.Uniform
import all LCSThreshold.Witness
import all LCSThreshold.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`LCSThreshold.Blocks, `LCSThreshold.Cube, `LCSThreshold.Defs, `LCSThreshold.Diagonal, `LCSThreshold.Drift, `LCSThreshold.Exact, `LCSThreshold.Fold, `LCSThreshold.Grid, `LCSThreshold.Limit, `LCSThreshold.Local, `LCSThreshold.Main, `LCSThreshold.Move, `LCSThreshold.Repeat, `LCSThreshold.Rules, `LCSThreshold.Tail, `LCSThreshold.Uniform, `LCSThreshold.Witness, `LCSThreshold.Solution]
  let required : List Name := [`LCSThresholdChallenge.lcs_le, `LCSThresholdChallenge.lcs_witness, `LCSThresholdChallenge.common_le, `LCSThresholdChallenge.lcs_comm, `LCSThresholdChallenge.lcs_compl, `LCSThresholdChallenge.trim, `LCSThresholdChallenge.one_bit_lipschitz, `LCSThresholdChallenge.superadd, `LCSThresholdChallenge.bounded, `LCSThresholdChallenge.constant_is_limit, `LCSThresholdChallenge.finite_threshold_witness, `LCSThresholdChallenge.cube_mgf, `LCSThresholdChallenge.pair_mgf, `LCSThresholdChallenge.folded_mgf, `LCSThresholdChallenge.exp_product, `LCSThresholdChallenge.exp_bound, `LCSThresholdChallenge.log_average, `LCSThresholdChallenge.sample_tail, `LCSThresholdChallenge.sharp_tail, `LCSThresholdChallenge.tail_bound, `LCSThresholdChallenge.mean_le_constant, `LCSThresholdChallenge.optimal_score_tail, `LCSThresholdChallenge.feasible_score_threshold, `LCSThresholdChallenge.lower_confidence_tail, `LCSThresholdChallenge.fixed_design_error, `LCSThresholdChallenge.reflected_mean, `LCSThresholdChallenge.get_common, `LCSThresholdChallenge.below_common, `LCSThresholdChallenge.reflected_le, `LCSThresholdChallenge.reflected_lip, `LCSThresholdChallenge.pref_sensitivity, `LCSThresholdChallenge.grid_bound, `LCSThresholdChallenge.diagonal_bound, `LCSThresholdChallenge.transfer_estimate, `LCSThresholdChallenge.finite_transfer, `LCSThresholdChallenge.accumulate, `LCSThresholdChallenge.asymptotic_rate, `LCSThresholdChallenge.fixed_sharp, `LCSThresholdChallenge.recorded_tail, `LCSThresholdChallenge.score_summary, `LCSThresholdChallenge.stored_range, `LCSThresholdChallenge.chain_range, `LCSThresholdChallenge.expand_chain, `LCSThresholdChallenge.expand_step, `LCSThresholdChallenge.deterministic, `LCSThresholdChallenge.grid_log, `LCSThresholdChallenge.uniform_witness]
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
