import GuaranteeComparison.Solution
import GuaranteeComparison.Pendants

open Lean Elab Command

elab "#auditGuaranteeComparison" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`GuaranteeComparison).isPrefixOf moduleName && moduleName != `GuaranteeComparison.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditGuaranteeComparison
