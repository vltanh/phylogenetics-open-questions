module
public meta import Lean.Elab.Command
import all RateHull.Bounds
import all RateHull.Defs
import all RateHull.Hull
import all RateHull.Lake
import all RateHull.Mixture
import all RateHull.Shift
import all RateHull.Star
import all RateHull.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`RateHull.Bounds, `RateHull.Defs, `RateHull.Hull, `RateHull.Lake, `RateHull.Mixture, `RateHull.Shift, `RateHull.Star, `RateHull.Solution]
  let required : List Name := [`RateHullChallenge.ratio, `RateHullChallenge.join, `RateHullChallenge.path, `RateHullChallenge.quartet, `RateHullChallenge.remove, `RateHullChallenge.increasing, `RateHullChallenge.recovered, `RateHullChallenge.atomic, `RateHullChallenge.expectation, `RateHullChallenge.sharp, `RateHullChallenge.uniform, `RateHullChallenge.nonsingular, `RateHullChallenge.translated, `RateHullChallenge.adjust, `RateHullChallenge.common, `RateHullChallenge.disguise, `RateHullChallenge.ambiguity, `RateHullChallenge.exampleValues, `RateHullChallenge.power, `RateHullChallenge.moment, `RateHullChallenge.star, `RateHullChallenge.cover, `RateHullChallenge.residual, `RateHullChallenge.productLoss, `RateHullChallenge.noJump, `RateHullChallenge.defect, `RateHullChallenge.defectMean, `RateHullChallenge.offDiagonal, `RateHullChallenge.inclusion, `RateHullChallenge.cross, `RateHullChallenge.average, `RateHullChallenge.lawAverage, `RateHullChallenge.margin]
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
