import Lean.Elab.Command
import MinimumSpread.Main
import MinimumSpread.Solution

open Lean Elab Command

/- Run after compilation to audit the library and independent Solution. -/
elab "#audit" : command => do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut checked : Nat := 0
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
