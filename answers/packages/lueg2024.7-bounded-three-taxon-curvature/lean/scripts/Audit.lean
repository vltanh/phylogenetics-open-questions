import Lean.Elab.Command
import WaldCurvature.Solution

open Lean Elab Command
elab "#audit_wald" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if (`WaldCurvature).isPrefixOf m && m != `WaldCurvature.Challenge then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!allowed.contains ·) then
          throwError m!"Nonstandard axiom in {c}: {axs}"
        count := count + 1
  unless count > 0 do
    throwError "No WaldCurvature declarations were imported."
  logInfo m!"Audited {count} declarations: standard axioms only."

#audit_wald
