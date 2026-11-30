module

public meta import Lean.Elab.Command
import all MinimumSpread.Defs
import all MinimumSpread.Runs
import all MinimumSpread.Incidence
import all MinimumSpread.Main
import all MinimumSpread.Solution

open Lean Elab Command

/- Run after compilation. This source was prepared but not executed. -/
elab "#audit" : command => do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut checked := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`MinimumSpread).isPrefixOf m && m != `MinimumSpread.Challenge then
      for name in d.constNames do
        let axioms ← liftCoreM <| Lean.collectAxioms name
        for ax in axioms do
          unless permitted.contains ax do
            throwError "Forbidden dependency {ax} in {name}"
        checked := checked + 1
  logInfo m!"Audited {checked} MinimumSpread declarations"

#audit
