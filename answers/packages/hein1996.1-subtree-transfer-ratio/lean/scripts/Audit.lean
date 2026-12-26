module
public meta import Lean.Elab.Command
import all TransferRatio.Attach
import all TransferRatio.Clusters
import all TransferRatio.Defs
import all TransferRatio.Extract
import all TransferRatio.Family
import all TransferRatio.Front
import all TransferRatio.Joint
import all TransferRatio.Marks
import all TransferRatio.Merge
import all TransferRatio.Moves
import all TransferRatio.Neighbor
import all TransferRatio.Optimum
import all TransferRatio.Paint
import all TransferRatio.Pendant
import all TransferRatio.Place
import all TransferRatio.Plug
import all TransferRatio.Preserve
import all TransferRatio.Relocate
import all TransferRatio.Results
import all TransferRatio.Sibling
import all TransferRatio.Split
import all TransferRatio.Trace
import all TransferRatio.View
import all TransferRatio.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`TransferRatio.Attach, `TransferRatio.Clusters, `TransferRatio.Defs, `TransferRatio.Extract, `TransferRatio.Family, `TransferRatio.Front, `TransferRatio.Joint, `TransferRatio.Marks, `TransferRatio.Merge, `TransferRatio.Moves, `TransferRatio.Neighbor, `TransferRatio.Optimum, `TransferRatio.Paint, `TransferRatio.Pendant, `TransferRatio.Place, `TransferRatio.Plug, `TransferRatio.Preserve, `TransferRatio.Relocate, `TransferRatio.Results, `TransferRatio.Sibling, `TransferRatio.Split, `TransferRatio.Trace, `TransferRatio.View, `TransferRatio.Solution]
  let required : List Name := [`TransferRatioChallenge.marked_distance, `TransferRatioChallenge.forest_path, `TransferRatioChallenge.approximation, `TransferRatioChallenge.approximation_path, `TransferRatioChallenge.attach_iff, `TransferRatioChallenge.receivers, `TransferRatioChallenge.marker_cost, `TransferRatioChallenge.zero_gap_iff, `TransferRatioChallenge.quadratic_transfer, `TransferRatioChallenge.linear_transfer]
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
