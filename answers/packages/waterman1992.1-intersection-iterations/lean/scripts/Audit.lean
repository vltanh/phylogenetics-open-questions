module
public meta import Lean.Elab.Command
import all ParametricIntersections.Blocks
import all ParametricIntersections.Bounds
import all ParametricIntersections.Counts
import all ParametricIntersections.Defs
import all ParametricIntersections.Endpoints
import all ParametricIntersections.Halving
import all ParametricIntersections.Loss
import all ParametricIntersections.Main
import all ParametricIntersections.Newton
import all ParametricIntersections.Spacing
import all ParametricIntersections.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ParametricIntersections.Blocks, `ParametricIntersections.Bounds, `ParametricIntersections.Counts, `ParametricIntersections.Defs, `ParametricIntersections.Endpoints, `ParametricIntersections.Halving, `ParametricIntersections.Loss, `ParametricIntersections.Main, `ParametricIntersections.Newton, `ParametricIntersections.Spacing, `ParametricIntersections.Solution]
  let required : List Name := [`ParametricIntersectionsChallenge.contraction, `ParametricIntersectionsChallenge.general_bound, `ParametricIntersectionsChallenge.integer_run_bound, `ParametricIntersectionsChallenge.spaced_run, `ParametricIntersectionsChallenge.local_size, `ParametricIntersectionsChallenge.ray_run_bound, `ParametricIntersectionsChallenge.angle_run_bound, `ParametricIntersectionsChallenge.ray_identity, `ParametricIntersectionsChallenge.ray_endpoint, `ParametricIntersectionsChallenge.ray_without_competitor, `ParametricIntersectionsChallenge.angle_endpoint, `ParametricIntersectionsChallenge.far_ray, `ParametricIntersectionsChallenge.far_angle, `ParametricIntersectionsChallenge.attained, `ParametricIntersectionsChallenge.block_upper, `ParametricIntersectionsChallenge.separated, `ParametricIntersectionsChallenge.sentinel, `ParametricIntersectionsChallenge.wrong_code, `ParametricIntersectionsChallenge.midpoint, `ParametricIntersectionsChallenge.halving_length, `ParametricIntersectionsChallenge.strip_trial, `ParametricIntersectionsChallenge.strip_back, `ParametricIntersectionsChallenge.fan_trial, `ParametricIntersectionsChallenge.fan_start, `ParametricIntersectionsChallenge.cost_sum, `ParametricIntersectionsChallenge.inward, `ParametricIntersectionsChallenge.exact_run, `ParametricIntersectionsChallenge.far_queries]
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
