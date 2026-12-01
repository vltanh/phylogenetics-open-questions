module

public meta import Lean.Elab.Command
import all MutationCollapse.Defs
import all MutationCollapse.Law
import all MutationCollapse.Bounds
import all MutationCollapse.Allocation
import all MutationCollapse.Main
import all MutationCollapse.Solution

/-! Future enforcing dependency audit. This file has not been executed. -/
open Lean Elab Command

namespace MutationCollapseAudit

meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_mutation_collapse" : command => do
  let env ← getEnv
  let mut checked := 0
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`MutationCollapse).isPrefixOf m && m != `MutationCollapse.Challenge then
      for n in d.constNames do
        let axs ← liftCoreM <| collectAxioms n
        checked := checked + 1
        if axs.any (!permitted.contains ·) then
          bad := bad.push n
          logError m!"Unexpected axiom dependencies for {n}: {axs}"
  unless bad.isEmpty do
    throwError m!"Nonstandard axiom dependencies: {bad}"
  logInfo m!"Checked {checked} production and Solution declarations; standard axioms only."

end MutationCollapseAudit

#audit_mutation_collapse
