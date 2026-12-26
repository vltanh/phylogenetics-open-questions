module
public meta import Lean.Elab.Command
import all SideSTAR.Defs
import all SideSTAR.Joins
import all SideSTAR.Limits
import all SideSTAR.Six
import all SideSTAR.Weights
import all SideSTAR.Witness
import all SideSTAR.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SideSTAR.Defs, `SideSTAR.Joins, `SideSTAR.Limits, `SideSTAR.Six, `SideSTAR.Weights, `SideSTAR.Witness, `SideSTAR.Solution]
  let required : List Name := [`SideSTARChallenge.moment, `SideSTARChallenge.survival, `SideSTARChallenge.correction, `SideSTARChallenge.variance, `SideSTARChallenge.uniqueWeights, `SideSTARChallenge.weightSign, `SideSTARChallenge.scoreDiff, `SideSTARChallenge.opposite, `SideSTARChallenge.signSum, `SideSTARChallenge.avgPos, `SideSTARChallenge.reduction, `SideSTARChallenge.averages, `SideSTARChallenge.tripleMeans, `SideSTARChallenge.high, `SideSTARChallenge.low, `SideSTARChallenge.interval, `SideSTARChallenge.alternatives, `SideSTARChallenge.standardGap, `SideSTARChallenge.longEdge, `SideSTARChallenge.five, `SideSTARChallenge.quartet, `SideSTARChallenge.caterpillar, `SideSTARChallenge.split, `SideSTARChallenge.exchange, `SideSTARChallenge.doubletons, `SideSTARChallenge.errorBudget, `SideSTARChallenge.available, `SideSTARChallenge.strictLimit, `SideSTARChallenge.falseTree]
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
