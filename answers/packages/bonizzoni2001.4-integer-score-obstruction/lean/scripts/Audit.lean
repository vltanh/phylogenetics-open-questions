module
public meta import Lean.Elab.Command
import all RepeatSP.Charge
import all RepeatSP.Copies
import all RepeatSP.Cursor
import all RepeatSP.Defs
import all RepeatSP.Encode
import all RepeatSP.Plan
import all RepeatSP.Precision
import all RepeatSP.Repeat
import all RepeatSP.Slice
import all RepeatSP.Trace
import all RepeatSP.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`RepeatSP.Charge, `RepeatSP.Copies, `RepeatSP.Cursor, `RepeatSP.Defs, `RepeatSP.Encode, `RepeatSP.Plan, `RepeatSP.Precision, `RepeatSP.Repeat, `RepeatSP.Slice, `RepeatSP.Trace, `RepeatSP.Solution]
  let required : List Name := [`RepeatSPChallenge.drift, `RepeatSPChallenge.hit, `RepeatSPChallenge.synchronize, `RepeatSPChallenge.project, `RepeatSPChallenge.extract, `RepeatSPChallenge.repeatLower, `RepeatSPChallenge.repeatUpper, `RepeatSPChallenge.averagePair, `RepeatSPChallenge.copyLower, `RepeatSPChallenge.copyUpper, `RepeatSPChallenge.amplify, `RepeatSPChallenge.upper, `RepeatSPChallenge.exactAt, `RepeatSPChallenge.recover, `RepeatSPChallenge.gap, `RepeatSPChallenge.size, `RepeatSPChallenge.indices, `RepeatSPChallenge.unitGuard]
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
