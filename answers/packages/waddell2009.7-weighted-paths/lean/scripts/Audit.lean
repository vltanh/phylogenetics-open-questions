module

public meta import Lean.Elab.Command
import all WeightedPaths.Main

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for auditedModule in [`WeightedPaths.Defs, `WeightedPaths.Main] do
    let some idx := env.header.moduleNames.idxOf? auditedModule
      | throwError "Audit module not loaded {auditedModule}"
    for decl in env.header.moduleData[idx]!.constNames do
      for ax in (← collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} for {decl}"
    logInfo m!"Standard axioms only in {auditedModule}"
