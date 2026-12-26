module

public meta import Lean.Elab.Command
import all BiconvexInput.Defs
import all BiconvexInput.Graphs
import all BiconvexInput.Queries
import all BiconvexInput.Main
import all BiconvexInput.Solution

/-! Enforcing audit of every public/private declaration in the proof modules and Solution. -/

open Lean Elab Command

elab "#auditBiconvexInput" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`BiconvexInput).isPrefixOf moduleName && moduleName != `BiconvexInput.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} library/Solution declarations; standard axioms only."

#auditBiconvexInput
