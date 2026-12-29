import SparseSPIn.Consistency
import SparseSPIn.Solution
import Lean.Elab.Command

open Lean Elab Command

elab "#audit_sparse_spin" : command => do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`SparseSPIn).isPrefixOf m && m != `SparseSPIn.Challenge then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!allowed.contains ·) then
          throwError "Unexpected dependencies in {c}: {axs}"
        count := count + 1
  if count == 0 then throwError "No project declarations audited"
  logInfo s!"Audited {count} library and Solution declarations: standard axioms only"

#audit_sparse_spin
