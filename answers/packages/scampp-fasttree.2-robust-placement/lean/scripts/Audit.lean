module

public meta import Lean.Elab.Command
import all RobustPlacement.Defs
import all RobustPlacement.Verified

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut found := false
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`RobustPlacement).isPrefixOf name then
      for decl in data.constNames do
        for axiomName in ← Lean.collectAxioms decl do
          unless axiomName ∈ allowed do throwError "{decl} depends on {axiomName}"
        found := true
  unless found do throwError "No RobustPlacement declarations found"
  logInfo "RobustPlacement declarations use only the allowed logical foundations."
