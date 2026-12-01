module
public meta import Lean.Elab.Command
import all HigherYule.Defs
import all HigherYule.Main
import all HigherYule.Solution
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (m,d) in env.header.moduleNames.zip env.header.moduleData do
    if (`HigherYule).isPrefixOf m then
      for c in d.constNames do
        count := count+1
        let axioms ← Lean.collectAxioms c
        unless axioms.all allowed.contains do
          throwError "{c} depends on {axioms}"
  unless count > 0 do throwError "No package declarations found"
  logInfo m!"Audited {count} public/private declarations in HigherYule and Solution."
