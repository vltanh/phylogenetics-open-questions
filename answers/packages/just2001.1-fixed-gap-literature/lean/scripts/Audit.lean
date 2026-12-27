module
public meta import Lean.Elab.Command
import all GapCut.Anchor
import all GapCut.Decode
import all GapCut.Defs
import all GapCut.Fixed
import all GapCut.Model
import all GapCut.Price
import all GapCut.Reduction
import all GapCut.Slots
import all GapCut.Supports
import all GapCut.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`GapCut.Anchor, `GapCut.Decode, `GapCut.Defs, `GapCut.Fixed, `GapCut.Model, `GapCut.Price, `GapCut.Reduction, `GapCut.Slots, `GapCut.Supports, `GapCut.Solution]
  let required : List Name := [`GapCutChallenge.run, `GapCutChallenge.gapBound, `GapCutChallenge.endPrice, `GapCutChallenge.unique, `GapCutChallenge.weights, `GapCutChallenge.mismatch, `GapCutChallenge.shifted, `GapCutChallenge.cap, `GapCutChallenge.exactBudget, `GapCutChallenge.attainable, `GapCutChallenge.edge, `GapCutChallenge.average, `GapCutChallenge.selectRow, `GapCutChallenge.decode, `GapCutChallenge.optimum, `GapCutChallenge.loss, `GapCutChallenge.capped, `GapCutChallenge.upper, `GapCutChallenge.reduction, `GapCutChallenge.incidence, `GapCutChallenge.fixed]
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
