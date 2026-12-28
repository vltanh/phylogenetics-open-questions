module
public meta import Lean.Elab.Command
import all BNNICertificates.Alternative
import all BNNICertificates.Change
import all BNNICertificates.Children
import all BNNICertificates.Defs
import all BNNICertificates.Depth
import all BNNICertificates.Disagreement
import all BNNICertificates.Eliminate
import all BNNICertificates.Evidence
import all BNNICertificates.Exchange
import all BNNICertificates.Factor
import all BNNICertificates.Finish
import all BNNICertificates.Gains
import all BNNICertificates.Kraft
import all BNNICertificates.Laminar
import all BNNICertificates.Lift
import all BNNICertificates.Linear
import all BNNICertificates.Localize
import all BNNICertificates.Norm
import all BNNICertificates.Panel
import all BNNICertificates.Ports
import all BNNICertificates.Protect
import all BNNICertificates.Recovery
import all BNNICertificates.Results
import all BNNICertificates.Root
import all BNNICertificates.Saturate
import all BNNICertificates.Scores
import all BNNICertificates.View
import all BNNICertificates.Weights
import all BNNICertificates.Width
import all BNNICertificates.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`BNNICertificates.Alternative, `BNNICertificates.Change, `BNNICertificates.Children, `BNNICertificates.Defs, `BNNICertificates.Depth, `BNNICertificates.Disagreement, `BNNICertificates.Eliminate, `BNNICertificates.Evidence, `BNNICertificates.Exchange, `BNNICertificates.Factor, `BNNICertificates.Finish, `BNNICertificates.Gains, `BNNICertificates.Kraft, `BNNICertificates.Laminar, `BNNICertificates.Lift, `BNNICertificates.Linear, `BNNICertificates.Localize, `BNNICertificates.Norm, `BNNICertificates.Panel, `BNNICertificates.Ports, `BNNICertificates.Protect, `BNNICertificates.Recovery, `BNNICertificates.Results, `BNNICertificates.Root, `BNNICertificates.Saturate, `BNNICertificates.Scores, `BNNICertificates.View, `BNNICertificates.Weights, `BNNICertificates.Width, `BNNICertificates.Solution]
  let required : List Name := [`BNNICertificatesChallenge.pairAlternative, `BNNICertificatesChallenge.row_sum, `BNNICertificatesChallenge.checked_row, `BNNICertificatesChallenge.finite_equivalence, `BNNICertificatesChallenge.checkedSmallCertificate, `BNNICertificatesChallenge.stable, `BNNICertificatesChallenge.preserveSplit, `BNNICertificatesChallenge.disagreement, `BNNICertificatesChallenge.any_width, `BNNICertificatesChallenge.lift_move, `BNNICertificatesChallenge.exact_lift, `BNNICertificatesChallenge.certificate_move, `BNNICertificatesChallenge.descent_from_table, `BNNICertificatesChallenge.refine_width, `BNNICertificatesChallenge.recovery_from_table, `BNNICertificatesChallenge.no_infinite, `BNNICertificatesChallenge.reaches_terminal, `BNNICertificatesChallenge.reaches_truth, `BNNICertificatesChallenge.universal_equivalence]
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
