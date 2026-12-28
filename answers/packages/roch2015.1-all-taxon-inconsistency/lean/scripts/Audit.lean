module

public meta import Lean.Elab.Command
import all ConcatenationNNI.Defs
import all ConcatenationNNI.Fitch
import all ConcatenationNNI.Bias
import all ConcatenationNNI.Quantitative
import all ConcatenationNNI.Transfer
import all ConcatenationNNI.Main
import all ConcatenationNNI.Solution

/-!
Prepared kernel dependency audit, not executed for this source-reviewed draft.
After building the libraries, run `lake env lean scripts/Audit.lean`.
Every constant from the project and the Solution is inspected, including helpers.
The Challenge is deliberately excluded: its 30 proof holes are submission targets.
An actual successful run would establish only the listed axiom check; it would not
formalize the paper's explicitly external MSC and Fitch-optimality inputs.
-/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut result : NameSet := {}
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    if (`ConcatenationNNI).isPrefixOf moduleName && moduleName != `ConcatenationNNI.Challenge then
      for name in data.constNames do
        result := result.insert name
  return result

elab "#audit" : command => do
  let env ← getEnv
  let constants := libraryConstants env
  let mut bad : Array Name := #[]
  for name in constants do
    let axioms ← liftCoreM <| collectAxioms name
    if axioms.any (!standardAxioms.contains ·) then
      bad := bad.push name
      logError m!"{name} depends on {axioms}"
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms used by: {bad}"
  logInfo m!"Checked {constants.size} project declarations; standard axioms only."

end Audit

#audit
