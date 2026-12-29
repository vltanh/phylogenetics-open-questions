module
public meta import Lean.Elab.Command
import all PivotPaths.Comparison
import all PivotPaths.Defs
import all PivotPaths.Solution

open Lean Elab Command

elab "#auditLibrary" : command => do
  let env ← getEnv
  let included : List Name := [
    `PivotPaths.Comparison,
    `PivotPaths.Defs,
    `PivotPaths.Solution]
  let required : List Name := [
    `PivotPathsChallenge.row_normalize,
    `PivotPathsChallenge.coordinate_inverse,
    `PivotPathsChallenge.linear_objective,
    `PivotPathsChallenge.derivative_scale,
    `PivotPathsChallenge.actual_derivative,
    `PivotPathsChallenge.ordered_step,
    `PivotPathsChallenge.positive_endpoint,
    `PivotPathsChallenge.moved_coordinate,
    `PivotPathsChallenge.blockers_match,
    `PivotPathsChallenge.choices_match,
    `PivotPathsChallenge.expected_steps]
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

#auditLibrary
