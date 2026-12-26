module
public meta import Lean.Elab.Command
import all BSPRRadius.Defs
import all BSPRRadius.Main
import all BSPRRadius.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`BSPRRadius.Defs, `BSPRRadius.Main, `BSPRRadius.Solution]
  let required : List Name := [`BSPRRadiusChallenge.path_positive_mass, `BSPRRadiusChallenge.stem_gain, `BSPRRadiusChallenge.one_move_radius, `BSPRRadiusChallenge.radius_bounds, `BSPRRadiusChallenge.global_finite_radius, `BSPRRadiusChallenge.sharp_disturbance, `BSPRRadiusChallenge.robust_neighbor, `BSPRRadiusChallenge.midpoint_upper_bound, `BSPRRadiusChallenge.convex_reduction_preserves_error, `BSPRRadiusChallenge.joint_bounds, `BSPRRadiusChallenge.opposite_ports, `BSPRRadiusChallenge.paired_norm, `BSPRRadiusChallenge.joint_improvement, `BSPRRadiusChallenge.joint_finite_radius, `BSPRRadiusChallenge.radius_limits]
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
