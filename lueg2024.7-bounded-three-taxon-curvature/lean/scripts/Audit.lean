module
public meta import Lean.Elab.Command
import all WaldCurvature.Algebra
import all WaldCurvature.Defs
import all WaldCurvature.Main
import all WaldCurvature.Regularity
import all WaldCurvature.Symmetric
import all WaldCurvature.Solution

open Lean Elab Command
elab "#audit_wald" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for m, d in env.header.moduleNames, env.header.moduleData do
    if (`WaldCurvature).isPrefixOf m && m != `WaldCurvature.Challenge then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!allowed.contains ·) then
          throwError m!"Nonstandard axiom in {c}: {axs}"
        count := count + 1
  logInfo m!"Audited {count} declarations: standard axioms only."

#audit_wald
