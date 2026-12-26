module
public meta import Lean.Elab.Command
import all DiscoCount.BlockDefs
import all DiscoCount.Blocks
import all DiscoCount.Defs
import all DiscoCount.Expansion
import all DiscoCount.Filtered
import all DiscoCount.Limits
import all DiscoCount.Moments
import all DiscoCount.Rare
import all DiscoCount.RareDefs
import all DiscoCount.Robustness
import all DiscoCount.Wings
import all DiscoCount.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`DiscoCount.BlockDefs, `DiscoCount.Blocks, `DiscoCount.Defs, `DiscoCount.Expansion, `DiscoCount.Filtered, `DiscoCount.Limits, `DiscoCount.Moments, `DiscoCount.Rare, `DiscoCount.RareDefs, `DiscoCount.Robustness, `DiscoCount.Wings, `DiscoCount.Solution]
  let required : List Name := [`DiscoCountChallenge.observed_first, `DiscoCountChallenge.observed_cross, `DiscoCountChallenge.survival_positive, `DiscoCountChallenge.copy_count_similarity, `DiscoCountChallenge.second_moment_step, `DiscoCountChallenge.positive_internal_increment, `DiscoCountChallenge.iid_ratio_limit, `DiscoCountChallenge.count_limit, `DiscoCountChallenge.height_distance, `DiscoCountChallenge.mean_comparison, `DiscoCountChallenge.sibling_separation, `DiscoCountChallenge.count_error, `DiscoCountChallenge.path_wing, `DiscoCountChallenge.positive_pendant, `DiscoCountChallenge.positive_unfiltered_internal_length, `DiscoCountChallenge.exchangeable_length, `DiscoCountChallenge.twin_reattachment, `DiscoCountChallenge.stable_optimum, `DiscoCountChallenge.filtered_quartet_violation, `DiscoCountChallenge.filtered_bme_improving_nni, `DiscoCountChallenge.block_quartet_violation, `DiscoCountChallenge.block_bme_improving_nni, `DiscoCountChallenge.rare_den_pos, `DiscoCountChallenge.rare_coefficients, `DiscoCountChallenge.rare_ranges, `DiscoCountChallenge.rare_tail, `DiscoCountChallenge.rare_ratio, `DiscoCountChallenge.rare_sign, `DiscoCountChallenge.rare_failure, `DiscoCountChallenge.rare_estimator, `DiscoCountChallenge.clock_error, `DiscoCountChallenge.clock_ratio, `DiscoCountChallenge.mask_error, `DiscoCountChallenge.expansion_error]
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
