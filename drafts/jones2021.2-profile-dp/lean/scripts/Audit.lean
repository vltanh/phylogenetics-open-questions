import Lean.Elab.Command
import ProfileDP.Solution

open Lean Elab Command

/- Audit declarations in the imported proof library and Solution. -/
elab "#audit_profile_dp" : command => do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ProfileDP).isPrefixOf m && m != `ProfileDP.Challenge then
      for name in d.constNames do
        let axioms ← liftCoreM <| Lean.collectAxioms name
        for ax in axioms do
          unless permitted.contains ax do
            throwError "Forbidden dependency {ax} in {name}"
        checked := checked + 1
  logInfo m!"Audited {checked} ProfileDP declarations"

#audit_profile_dp
