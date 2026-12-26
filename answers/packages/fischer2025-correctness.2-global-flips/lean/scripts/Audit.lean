module
public meta import Lean.Elab.Command
import all GlobalFlips.Charge
import all GlobalFlips.Defs
import all GlobalFlips.Drift
import all GlobalFlips.Flow
import all GlobalFlips.Local
import all GlobalFlips.Margin
import all GlobalFlips.Messages
import all GlobalFlips.Model
import all GlobalFlips.Range
import all GlobalFlips.Sum
import all GlobalFlips.Two
import all GlobalFlips.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`GlobalFlips.Charge, `GlobalFlips.Defs, `GlobalFlips.Drift, `GlobalFlips.Flow, `GlobalFlips.Local, `GlobalFlips.Margin, `GlobalFlips.Messages, `GlobalFlips.Model, `GlobalFlips.Range, `GlobalFlips.Sum, `GlobalFlips.Two, `GlobalFlips.Solution]
  let required : List Name := [`GlobalFlipsChallenge.vertex, `GlobalFlipsChallenge.associative, `GlobalFlipsChallenge.shift, `GlobalFlipsChallenge.separate, `GlobalFlipsChallenge.fromSplits, `GlobalFlipsChallenge.lowerSlope, `GlobalFlipsChallenge.lower, `GlobalFlipsChallenge.localFlow, `GlobalFlipsChallenge.reverseCost, `GlobalFlipsChallenge.byColour, `GlobalFlipsChallenge.driftIdentity, `GlobalFlipsChallenge.profile, `GlobalFlipsChallenge.pairData, `GlobalFlipsChallenge.transport, `GlobalFlipsChallenge.recurrence, `GlobalFlipsChallenge.difference, `GlobalFlipsChallenge.initial, `GlobalFlipsChallenge.growth, `GlobalFlipsChallenge.globalBound, `GlobalFlipsChallenge.outflow, `GlobalFlipsChallenge.edgeBound, `GlobalFlipsChallenge.incoming, `GlobalFlipsChallenge.cost, `GlobalFlipsChallenge.positiveTwo, `GlobalFlipsChallenge.scoreTwo, `GlobalFlipsChallenge.scoreOne, `GlobalFlipsChallenge.scoreThree, `GlobalFlipsChallenge.twenty, `GlobalFlipsChallenge.fischer]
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
