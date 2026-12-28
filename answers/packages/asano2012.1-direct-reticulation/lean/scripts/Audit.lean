module
public meta import Lean.Elab.Command
import all DirectRF.Compare
import all DirectRF.Defs
import all DirectRF.Distance
import all DirectRF.Forest
import all DirectRF.Mark
import all DirectRF.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`DirectRF.Compare, `DirectRF.Defs, `DirectRF.Distance, `DirectRF.Forest, `DirectRF.Mark, `DirectRF.Solution]
  let required : List Name := [`DirectRFChallenge.entry, `DirectRFChallenge.inside, `DirectRFChallenge.propagate, `DirectRFChallenge.certificate, `DirectRFChallenge.marks, `DirectRFChallenge.marked, `DirectRFChallenge.unique, `DirectRFChallenge.away, `DirectRFChallenge.expand, `DirectRFChallenge.interval, `DirectRFChallenge.compare, `DirectRFChallenge.discard, `DirectRFChallenge.refine, `DirectRFChallenge.multiplicity, `DirectRFChallenge.distance, `DirectRFChallenge.orthogonal]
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
