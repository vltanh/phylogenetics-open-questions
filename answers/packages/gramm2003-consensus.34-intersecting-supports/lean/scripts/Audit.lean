module
public meta import Lean.Elab.Command
import all PivotPhase.Compression
import all PivotPhase.Defs
import all PivotPhase.Extend
import all PivotPhase.Local
import all PivotPhase.Paths
import all PivotPhase.Samples
import all PivotPhase.Signs
import all PivotPhase.System
import all PivotPhase.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`PivotPhase.Compression, `PivotPhase.Defs, `PivotPhase.Extend, `PivotPhase.Local, `PivotPhase.Paths, `PivotPhase.Samples, `PivotPhase.Signs, `PivotPhase.System, `PivotPhase.Solution]
  let required : List Name := [`PivotPhaseChallenge.test, `PivotPhaseChallenge.sound, `PivotPhaseChallenge.complete, `PivotPhaseChallenge.triple, `PivotPhaseChallenge.small, `PivotPhaseChallenge.bound, `PivotPhaseChallenge.reduction, `PivotPhaseChallenge.edge, `PivotPhaseChallenge.gate, `PivotPhaseChallenge.toggle, `PivotPhaseChallenge.separator, `PivotPhaseChallenge.branch, `PivotPhaseChallenge.chain, `PivotPhaseChallenge.span, `PivotPhaseChallenge.anchor, `PivotPhaseChallenge.phase]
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
