module
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms
import all GapJoin.Defs
import all GapJoin.Sweep
import all GapJoin.Dominance
import all GapJoin.Join
import all GapJoin.Main
import all GapJoin.Column
import all GapJoin.Solution

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mods := [`GapJoin.Defs, `GapJoin.Sweep, `GapJoin.Dominance, `GapJoin.Join, `GapJoin.Main, `GapJoin.Column, `GapJoin.Solution]
  let mut checked : Nat := 0
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if mods.contains env.header.moduleNames[idx.toNat]! then
        let axioms ← liftCoreM (collectAxioms n)
        for ax in axioms do
          unless allowed.contains ax do throwError "{n} depends on {ax}"
        checked := checked + 1
  if checked = 0 then throwError "empty library audit"
  logInfo m!"Audited {checked} declarations including generated helpers."
