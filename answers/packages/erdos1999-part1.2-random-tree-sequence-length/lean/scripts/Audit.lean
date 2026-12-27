module
public meta import Lean.Elab.Command
import all RandomTreeDistance.Accuracy
import all RandomTreeDistance.Critical
import all RandomTreeDistance.Defs
import all RandomTreeDistance.Deviation
import all RandomTreeDistance.Law
import all RandomTreeDistance.Main
import all RandomTreeDistance.Moments
import all RandomTreeDistance.Pair
import all RandomTreeDistance.Profile
import all RandomTreeDistance.Reverse
import all RandomTreeDistance.Rough
import all RandomTreeDistance.Saturate
import all RandomTreeDistance.Sharp
import all RandomTreeDistance.Space
import all RandomTreeDistance.Tilt
import all RandomTreeDistance.Weighted
import all RandomTreeDistance.Window
import all RandomTreeDistance.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`RandomTreeDistance.Accuracy, `RandomTreeDistance.Critical, `RandomTreeDistance.Defs, `RandomTreeDistance.Deviation, `RandomTreeDistance.Law, `RandomTreeDistance.Main, `RandomTreeDistance.Moments, `RandomTreeDistance.Pair, `RandomTreeDistance.Profile, `RandomTreeDistance.Reverse, `RandomTreeDistance.Rough, `RandomTreeDistance.Saturate, `RandomTreeDistance.Sharp, `RandomTreeDistance.Space, `RandomTreeDistance.Tilt, `RandomTreeDistance.Weighted, `RandomTreeDistance.Window, `RandomTreeDistance.Solution]
  let required : List Name := [`RandomTreeDistanceChallenge.distance_defined_iff, `RandomTreeDistanceChallenge.likelihood_moments, `RandomTreeDistanceChallenge.pair_probability_upper, `RandomTreeDistanceChallenge.conditional_upper, `RandomTreeDistanceChallenge.joint_probability_upper, `RandomTreeDistanceChallenge.joint_sample_lower, `RandomTreeDistanceChallenge.uniform_fixed_confidence, `RandomTreeDistanceChallenge.uniform_consistency_iff, `RandomTreeDistanceChallenge.yule_polynomial_bounds, `RandomTreeDistanceChallenge.variable_rate_bounds, `RandomTreeDistanceChallenge.spacedLeaves, `RandomTreeDistanceChallenge.site_law, `RandomTreeDistanceChallenge.pair_unit, `RandomTreeDistanceChallenge.pair_mean, `RandomTreeDistanceChallenge.pair_mult, `RandomTreeDistanceChallenge.dist_nonneg, `RandomTreeDistanceChallenge.dist_self, `RandomTreeDistanceChallenge.dist_le, `RandomTreeDistanceChallenge.diam_attained, `RandomTreeDistanceChallenge.simultaneousPositive, `RandomTreeDistanceChallenge.diameterObstruction, `RandomTreeDistanceChallenge.signed_deviation, `RandomTreeDistanceChallenge.log_accuracy, `RandomTreeDistanceChallenge.pathAccuracy, `RandomTreeDistanceChallenge.dominatedAccuracy, `RandomTreeDistanceChallenge.diameterFloor, `RandomTreeDistanceChallenge.weightedAccuracy, `RandomTreeDistanceChallenge.finiteSaturation, `RandomTreeDistanceChallenge.farDiameterSaturation, `RandomTreeDistanceChallenge.treeBounds, `RandomTreeDistanceChallenge.weightedLimit, `RandomTreeDistanceChallenge.uniformSharpCurve, `RandomTreeDistanceChallenge.yuleSharpExponent, `RandomTreeDistanceChallenge.windowFloor, `RandomTreeDistanceChallenge.windowRecovery, `RandomTreeDistanceChallenge.windowObstruction, `RandomTreeDistanceChallenge.windowConfidence, `RandomTreeDistanceChallenge.criticalConsistency, `RandomTreeDistanceChallenge.heightWindow, `RandomTreeDistanceChallenge.yuleWindow]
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
