module
public meta import Lean.Elab.Command
import all BinaryPad.Budget
import all BinaryPad.Charge
import all BinaryPad.Chunks
import all BinaryPad.Clauses
import all BinaryPad.Defs
import all BinaryPad.Extract
import all BinaryPad.Frame
import all BinaryPad.Lower
import all BinaryPad.Payload
import all BinaryPad.Results
import all BinaryPad.Size
import all BinaryPad.Slots
import all BinaryPad.Span
import all BinaryPad.Tape
import all BinaryPad.Upper
import all BinaryPad.Window
import all BinaryPad.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`BinaryPad.Budget, `BinaryPad.Charge, `BinaryPad.Chunks, `BinaryPad.Clauses, `BinaryPad.Defs, `BinaryPad.Extract, `BinaryPad.Frame, `BinaryPad.Lower, `BinaryPad.Payload, `BinaryPad.Results, `BinaryPad.Size, `BinaryPad.Slots, `BinaryPad.Span, `BinaryPad.Tape, `BinaryPad.Upper, `BinaryPad.Window, `BinaryPad.Solution]
  let required : List Name := [`BinaryPadChallenge.exists_tight, `BinaryPadChallenge.one_slot, `BinaryPadChallenge.tape_upper, `BinaryPadChallenge.allocation, `BinaryPadChallenge.reserve, `BinaryPadChallenge.extract, `BinaryPadChallenge.selection, `BinaryPadChallenge.code_upper, `BinaryPadChallenge.column_test, `BinaryPadChallenge.payload_test, `BinaryPadChallenge.list_test, `BinaryPadChallenge.linear_length, `BinaryPadChallenge.equalize_ok, `BinaryPadChallenge.global_test, `BinaryPadChallenge.equal_test]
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
