module
public meta import Lean.Elab.Command
import all ParityTree.Bound
import all ParityTree.Branch
import all ParityTree.Defs
import all ParityTree.Event
import all ParityTree.Face
import all ParityTree.Lift
import all ParityTree.Risk
import all ParityTree.Sharp
import all ParityTree.Sum
import all ParityTree.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ParityTree.Bound, `ParityTree.Branch, `ParityTree.Defs, `ParityTree.Event, `ParityTree.Face, `ParityTree.Lift, `ParityTree.Risk, `ParityTree.Sharp, `ParityTree.Sum, `ParityTree.Solution]
  let required : List Name := [`ParityTreeChallenge.chain_output, `ParityTreeChallenge.predictor, `ParityTreeChallenge.clean_risk, `ParityTreeChallenge.face_test, `ParityTreeChallenge.cube_bound, `ParityTreeChallenge.projected_bound, `ParityTreeChallenge.near_three, `ParityTreeChallenge.near_total, `ParityTreeChallenge.near_error, `ParityTreeChallenge.sharp, `ParityTreeChallenge.project_three, `ParityTreeChallenge.project_target, `ParityTreeChallenge.branch_bound, `ParityTreeChallenge.lift_error, `ParityTreeChallenge.branch_attain]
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
