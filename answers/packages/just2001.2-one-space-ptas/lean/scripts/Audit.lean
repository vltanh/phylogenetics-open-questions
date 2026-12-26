module
public meta import Lean.Elab.Command
import all ShiftSP.Alignment
import all ShiftSP.Approx
import all ShiftSP.Defs
import all ShiftSP.Encoding
import all ShiftSP.Fees
import all ShiftSP.Greedy
import all ShiftSP.Menu
import all ShiftSP.Reference
import all ShiftSP.Sample
import all ShiftSP.Words
import all ShiftSP.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ShiftSP.Alignment, `ShiftSP.Approx, `ShiftSP.Defs, `ShiftSP.Encoding, `ShiftSP.Fees, `ShiftSP.Greedy, `ShiftSP.Menu, `ShiftSP.Reference, `ShiftSP.Sample, `ShiftSP.Words, `ShiftSP.Solution]
  let required : List Name := [`ShiftSPChallenge.metric, `ShiftSPChallenge.padColumn, `ShiftSPChallenge.shiftId, `ShiftSPChallenge.placements, `ShiftSPChallenge.compaction, `ShiftSPChallenge.normalized, `ShiftSPChallenge.center, `ShiftSPChallenge.discrepancy, `ShiftSPChallenge.sample, `ShiftSPChallenge.anchor, `ShiftSPChallenge.vectorBudget, `ShiftSPChallenge.exactFuture, `ShiftSPChallenge.residual, `ShiftSPChallenge.step, `ShiftSPChallenge.comparison, `ShiftSPChallenge.accuracy, `ShiftSPChallenge.approx, `ShiftSPChallenge.divergence, `ShiftSPChallenge.price, `ShiftSPChallenge.changeBound, `ShiftSPChallenge.representation, `ShiftSPChallenge.validTable, `ShiftSPChallenge.indicator, `ShiftSPChallenge.validFee, `ShiftSPChallenge.observed, `ShiftSPChallenge.menu]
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
