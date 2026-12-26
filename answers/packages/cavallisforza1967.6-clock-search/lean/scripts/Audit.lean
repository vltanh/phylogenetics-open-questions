module
public meta import Lean.Elab.Command
import all BrownianSearch.Bounds
import all BrownianSearch.Defs
import all BrownianSearch.Energy
import all BrownianSearch.Global
import all BrownianSearch.Profile
import all BrownianSearch.Rectangle
import all BrownianSearch.Threshold
import all BrownianSearch.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`BrownianSearch.Bounds, `BrownianSearch.Defs, `BrownianSearch.Energy, `BrownianSearch.Global, `BrownianSearch.Profile, `BrownianSearch.Rectangle, `BrownianSearch.Threshold, `BrownianSearch.Solution]
  let required : List Name := [`BrownianSearchChallenge.harmonic, `BrownianSearchChallenge.prune, `BrownianSearchChallenge.factor, `BrownianSearchChallenge.edgeBound, `BrownianSearchChallenge.completePair, `BrownianSearchChallenge.mergeEnergy, `BrownianSearchChallenge.pathEnergy, `BrownianSearchChallenge.separation, `BrownianSearchChallenge.box, `BrownianSearchChallenge.attained, `BrownianSearchChallenge.scaleFit, `BrownianSearchChallenge.compareScores, `BrownianSearchChallenge.face, `BrownianSearchChallenge.reduced, `BrownianSearchChallenge.bestFace, `BrownianSearchChallenge.collapse, `BrownianSearchChallenge.shapeIdentity, `BrownianSearchChallenge.increasing, `BrownianSearchChallenge.shapeD, `BrownianSearchChallenge.minimumAt, `BrownianSearchChallenge.threshold, `BrownianSearchChallenge.productBound, `BrownianSearchChallenge.splitBound, `BrownianSearchChallenge.horizontal, `BrownianSearchChallenge.vertical, `BrownianSearchChallenge.diagonal, `BrownianSearchChallenge.stationaryShape, `BrownianSearchChallenge.globalFit, `BrownianSearchChallenge.family, `BrownianSearchChallenge.onlyCherry]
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
