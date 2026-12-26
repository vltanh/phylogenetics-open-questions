module

public meta import Lean.Elab.Command
import all HomologyInstability.Defs
import all HomologyInstability.Counting
import all HomologyInstability.Construction
import all HomologyInstability.Main
import all HomologyInstability.Solution

open Lean Elab Command

namespace HomologyInstabilityAudit

meta def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_homology" : command => do
  let env ← getEnv
  let mut checked := 0
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`HomologyInstability).isPrefixOf m && m != `HomologyInstability.Challenge then
      for c in d.constNames do
        let axioms ← liftCoreM <| collectAxioms c
        checked := checked + 1
        if axioms.any (!allowed.contains ·) then bad := bad.push c
  unless bad.isEmpty do
    throwError m!"Unexpected axiom dependencies: {bad}"
  logInfo m!"Audited {checked} library/Solution declarations; only standard permitted axioms."

end HomologyInstabilityAudit

#audit_homology
