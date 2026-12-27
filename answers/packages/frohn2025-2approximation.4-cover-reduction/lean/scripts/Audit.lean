module
public meta import Lean.Elab.Command
import all CoverTransfer.Boundary
import all CoverTransfer.Colour
import all CoverTransfer.Defs
import all CoverTransfer.Errors
import all CoverTransfer.Formula
import all CoverTransfer.Layers
import all CoverTransfer.Linear
import all CoverTransfer.Main
import all CoverTransfer.Optimum
import all CoverTransfer.Paths
import all CoverTransfer.PortDefs
import all CoverTransfer.Recovery
import all CoverTransfer.Schedule
import all CoverTransfer.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CoverTransfer.Boundary, `CoverTransfer.Colour, `CoverTransfer.Defs, `CoverTransfer.Errors, `CoverTransfer.Formula, `CoverTransfer.Layers, `CoverTransfer.Linear, `CoverTransfer.Main, `CoverTransfer.Optimum, `CoverTransfer.Paths, `CoverTransfer.PortDefs, `CoverTransfer.Recovery, `CoverTransfer.Schedule, `CoverTransfer.Solution]
  let required : List Name := [`CoverTransfer.recover_covers, `CoverTransfer.recover_card_bound, `CoverTransfer.recover_budget, `CoverTransfer.exact_optimum_from_charges, `CoverTransfer.fixed_factor_transfers, `CoverTransfer.gap_parameter, `CoverTransfer.along, `CoverTransfer.paid, `CoverTransfer.twoEnds, `CoverTransfer.costAt, `CoverTransfer.legalConstant, `CoverTransfer.free, `CoverTransfer.privateCost, `CoverTransfer.missingCost, `CoverTransfer.noPort, `CoverTransfer.patch, `CoverTransfer.coverTrace, `CoverTransfer.minimumTrace, `CoverTransfer.transfer, `CoverTransfer.extract, `CoverTransfer.feasible, `CoverTransfer.repeatGap, `CoverTransfer.layerTest, `CoverTransfer.pairTest, `CoverTransfer.tripleTest, `CoverTransfer.clause, `CoverTransfer.normalize, `CoverTransfer.polarity, `CoverTransfer.testLaw, `CoverTransfer.encode, `CoverTransfer.portTest, `CoverTransfer.degreeBound, `CoverTransfer.chargeErrors, `CoverTransfer.linearGap, `CoverTransfer.validOrder, `CoverTransfer.optimizeRoute, `CoverTransfer.exactEnergy, `CoverTransfer.energyZero, `CoverTransfer.decision, `CoverTransfer.boundedLoss, `CoverTransfer.augmented, `CoverTransfer.labelled, `CoverTransfer.oneRun]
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
