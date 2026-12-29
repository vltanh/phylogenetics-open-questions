module

public meta import Lean.Elab.Command
import all SandwichUniqueness.Defs
import all SandwichUniqueness.Core
import all SandwichUniqueness.Prune
import all SandwichUniqueness.Cograph
import all SandwichUniqueness.Main
import all SandwichUniqueness.Solution

/-!
Audit the compiled library and Solution after `lake build`. The Challenge
contains intentional placeholders and is excluded.
-/

open Lean Elab Command

namespace SandwichAudit

meta def permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut answer : NameSet := {}
  for (moduleName, moduleData) in env.header.moduleNames.zip env.header.moduleData do
    if (`SandwichUniqueness).isPrefixOf moduleName &&
        moduleName != `SandwichUniqueness.Challenge then
      for name in moduleData.constNames do
        answer := answer.insert name
  return answer

elab "#audit_sandwich" : command => do
  let env ← getEnv
  let names := libraryConstants env
  let mut rejected : Array Name := #[]
  for name in names do
    let axioms ← liftCoreM <| collectAxioms name
    if axioms.any (!permitted.contains ·) then
      rejected := rejected.push name
  unless rejected.isEmpty do
    throwError m!"Nonstandard axioms: {rejected}"
  logInfo m!"Audited {names.size} declarations; only standard axioms were used."

end SandwichAudit

#audit_sandwich
