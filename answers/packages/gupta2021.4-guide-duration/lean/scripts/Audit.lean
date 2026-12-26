module
public meta import Lean.Elab.Command
import all GuideDuration.Attain
import all GuideDuration.Bounds
import all GuideDuration.Defs
import all GuideDuration.Main
import all GuideDuration.Mean
import all GuideDuration.Mixture
import all GuideDuration.Modal
import all GuideDuration.Pairs
import all GuideDuration.Paths
import all GuideDuration.Reversal
import all GuideDuration.Risk
import all GuideDuration.Sensitivity
import all GuideDuration.Sharp
import all GuideDuration.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`GuideDuration.Attain, `GuideDuration.Bounds, `GuideDuration.Defs, `GuideDuration.Main, `GuideDuration.Mean, `GuideDuration.Mixture, `GuideDuration.Modal, `GuideDuration.Pairs, `GuideDuration.Paths, `GuideDuration.Reversal, `GuideDuration.Risk, `GuideDuration.Sensitivity, `GuideDuration.Sharp, `GuideDuration.Solution]
  let required : List Name := [`GuideDurationChallenge.benchmark_boundary, `GuideDurationChallenge.benchmark_rounding_certificates, `GuideDurationChallenge.weighted_decoder_block_score, `GuideDurationChallenge.sp_loss_eq_block_disagreements, `GuideDurationChallenge.comparison_formula, `GuideDurationChallenge.refresh_reversible, `GuideDurationChallenge.modal_bounds, `GuideDurationChallenge.residual_lower, `GuideDurationChallenge.sharp_envelope, `GuideDurationChallenge.envelope_attained, `GuideDurationChallenge.realized_difference, `GuideDurationChallenge.contrast_expansion, `GuideDurationChallenge.history_envelope, `GuideDurationChallenge.sign_zones, `GuideDurationChallenge.every_sample_length, `GuideDurationChallenge.opposite_finite_run_orderings, `GuideDurationChallenge.score_interval, `GuideDurationChallenge.robust_guide, `GuideDurationChallenge.robust_joint, `GuideDurationChallenge.balanced_cases, `GuideDurationChallenge.decoder_scores]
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
