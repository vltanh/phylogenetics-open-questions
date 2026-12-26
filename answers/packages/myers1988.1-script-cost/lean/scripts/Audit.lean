module
public meta import Lean.Elab.Command
import all TraceCost.Defs
import all TraceCost.Flat
import all TraceCost.Gaps
import all TraceCost.Packed
import all TraceCost.Scan
import all TraceCost.Space
import all TraceCost.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`TraceCost.Defs, `TraceCost.Flat, `TraceCost.Gaps, `TraceCost.Packed, `TraceCost.Scan, `TraceCost.Space, `TraceCost.Solution]
  let required : List Name := [`TraceCostChallenge.lower, `TraceCostChallenge.attain, `TraceCostChallenge.optimum, `TraceCostChallenge.forced, `TraceCostChallenge.obstruction, `TraceCostChallenge.no_constant, `TraceCostChallenge.same, `TraceCostChallenge.zero_iff, `TraceCostChallenge.one_gap, `TraceCostChallenge.prepend, `TraceCostChallenge.deliver, `TraceCostChallenge.classified, `TraceCostChallenge.shorter, `TraceCostChallenge.test, `TraceCostChallenge.scan, `TraceCostChallenge.overhead, `TraceCostChallenge.separation, `TraceCostChallenge.positiveScore, `TraceCostChallenge.packed, `TraceCostChallenge.half, `TraceCostChallenge.area, `TraceCostChallenge.work, `TraceCostChallenge.frontier, `TraceCostChallenge.space, `TraceCostChallenge.vertex, `TraceCostChallenge.wave, `TraceCostChallenge.balance, `TraceCostChallenge.profiles, `TraceCostChallenge.positive]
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
