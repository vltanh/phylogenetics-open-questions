module
public meta import Lean.Elab.Command
import all RFOrder.Boundary
import all RFOrder.Defs
import all RFOrder.Metric
import all RFOrder.Order
import all RFOrder.Pair
import all RFOrder.Rank
import all RFOrder.Shortcut
import all RFOrder.Threshold
import all RFOrder.Time
import all RFOrder.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`RFOrder.Boundary, `RFOrder.Defs, `RFOrder.Metric, `RFOrder.Order, `RFOrder.Pair, `RFOrder.Rank, `RFOrder.Shortcut, `RFOrder.Threshold, `RFOrder.Time, `RFOrder.Solution]
  let required : List Name := [`RFOrderChallenge.nested, `RFOrderChallenge.strictRank, `RFOrderChallenge.inject, `RFOrderChallenge.ranks, `RFOrderChallenge.matchCode, `RFOrderChallenge.alignment, `RFOrderChallenge.readOrder, `RFOrderChallenge.transport, `RFOrderChallenge.coverArc, `RFOrderChallenge.transferCover, `RFOrderChallenge.transferToken, `RFOrderChallenge.forced, `RFOrderChallenge.smaller, `RFOrderChallenge.criterion, `RFOrderChallenge.shortcuts, `RFOrderChallenge.recover, `RFOrderChallenge.symmetric, `RFOrderChallenge.triangle, `RFOrderChallenge.zeroCounts, `RFOrderChallenge.mapPath, `RFOrderChallenge.isometric, `RFOrderChallenge.separate, `RFOrderChallenge.mainResult, `RFOrderChallenge.semiRegular, `RFOrderChallenge.orderCode, `RFOrderChallenge.orderZero, `RFOrderChallenge.exactTest, `RFOrderChallenge.lastStep, `RFOrderChallenge.witness, `RFOrderChallenge.comparable, `RFOrderChallenge.clockPath, `RFOrderChallenge.temporalCover, `RFOrderChallenge.unary, `RFOrderChallenge.timedMetric, `RFOrderChallenge.collision, `RFOrderChallenge.threshold]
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
