module
public meta import Lean.Elab.Command
import all MetricPieces.Add
import all MetricPieces.Chain
import all MetricPieces.Defs
import all MetricPieces.Fit
import all MetricPieces.Join
import all MetricPieces.Rate
import all MetricPieces.Scale
import all MetricPieces.Walk
import all MetricPieces.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`MetricPieces.Add, `MetricPieces.Chain, `MetricPieces.Defs, `MetricPieces.Fit, `MetricPieces.Join, `MetricPieces.Rate, `MetricPieces.Scale, `MetricPieces.Walk, `MetricPieces.Solution]
  let required : List Name := [`MetricPiecesChallenge.packing, `MetricPiecesChallenge.tree_join, `MetricPiecesChallenge.combine, `MetricPiecesChallenge.exact_join, `MetricPiecesChallenge.spread, `MetricPiecesChallenge.stretch, `MetricPiecesChallenge.reduction, `MetricPiecesChallenge.universal, `MetricPiecesChallenge.local_small, `MetricPiecesChallenge.additive, `MetricPiecesChallenge.local_global, `MetricPiecesChallenge.rate, `MetricPiecesChallenge.exact_local]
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
