module
public meta import Lean.Elab.Command
import all StemShift.Connect
import all StemShift.Defs
import all StemShift.Factor
import all StemShift.Finite
import all StemShift.Match
import all StemShift.Obstruction
import all StemShift.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`StemShift.Connect, `StemShift.Defs, `StemShift.Factor, `StemShift.Finite, `StemShift.Match, `StemShift.Obstruction, `StemShift.Solution]
  let required : List Name := [`StemShiftChallenge.openCase, `StemShiftChallenge.children, `StemShiftChallenge.fixed, `StemShiftChallenge.rows, `StemShiftChallenge.recurs, `StemShiftChallenge.descent, `StemShiftChallenge.repetition, `StemShiftChallenge.rigid, `StemShiftChallenge.test, `StemShiftChallenge.endpoints, `StemShiftChallenge.stem, `StemShiftChallenge.assemble, `StemShiftChallenge.overlap, `StemShiftChallenge.collision, `StemShiftChallenge.relations, `StemShiftChallenge.independent, `StemShiftChallenge.extreme, `StemShiftChallenge.descendant, `StemShiftChallenge.singleRow, `StemShiftChallenge.sameDepths, `StemShiftChallenge.multiplicity, `StemShiftChallenge.occurrences, `StemShiftChallenge.shortBound]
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
