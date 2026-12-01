module
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms
import all QuartetApprox.Defs
import all QuartetApprox.Models
import all QuartetApprox.Bounds
import all QuartetApprox.Trees
import all QuartetApprox.Charging
import all QuartetApprox.Paper
import all QuartetApprox.Solution

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mods := [`QuartetApprox.Defs, `QuartetApprox.Models, `QuartetApprox.Bounds, `QuartetApprox.Trees, `QuartetApprox.Charging, `QuartetApprox.Paper, `QuartetApprox.Solution]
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
