module
public meta import Lean.Elab.Command
import all BoundedIndegree.Solution

open Lean Elab Command

elab "#audit_bounded_indegree" : command => do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m == `BoundedIndegree.Solution then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!allowed.contains ·) then
          throwError "Unexpected axiom dependency in {c}: {axs}"
        count := count + 1
  if count == 0 then throwError "No Solution declarations were audited"
  logInfo s!"Audited {count} Solution declarations: standard axioms only"

#audit_bounded_indegree
