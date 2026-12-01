module
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms
import all StarGraphs.Defs
import all StarGraphs.Blocks
import all StarGraphs.Optimum
import all StarGraphs.Hardness
import all StarGraphs.Main
import all StarGraphs.Solution

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mods := [`StarGraphs.Defs, `StarGraphs.Blocks, `StarGraphs.Optimum, `StarGraphs.Hardness, `StarGraphs.Main, `StarGraphs.Solution]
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
