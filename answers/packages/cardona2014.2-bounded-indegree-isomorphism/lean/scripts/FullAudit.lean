import BoundedIndegree.Main
import Lean.Elab.Command

open Lean Elab Command

elab "#audit_bounded_indegree_library" : command => do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`BoundedIndegree).isPrefixOf m && m != `BoundedIndegree.Challenge then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!allowed.contains ·) then
          throwError "Unexpected axiom dependency in {c}: {axs}"
        count := count + 1
  if count == 0 then throwError "No library declarations were audited"
  logInfo s!"Audited {count} library declarations: standard axioms only"

#audit_bounded_indegree_library
