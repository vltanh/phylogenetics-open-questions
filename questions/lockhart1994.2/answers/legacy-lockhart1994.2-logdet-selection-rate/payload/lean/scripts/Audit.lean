module
public meta import Lean.Elab.Command
import all LogDetRate.Defs
import all LogDetRate.Concentration
import all LogDetRate.Main
import all LogDetRate.Solution
open Lean Elab Command
/- Fail on any nonstandard axiom in every public/private package declaration. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (m,d) in env.header.moduleNames.zip env.header.moduleData do
    if (`LogDetRate).isPrefixOf m then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        unless axioms.all allowed.contains do throwError "{c} depends on {axioms}"
        checked := checked+1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} public/private declarations in LogDetRate and Solution."
