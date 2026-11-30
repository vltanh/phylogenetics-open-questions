module

public meta import Lean.Elab.Command
import all ProfileDP.Defs
import all ProfileDP.Extrema
import all ProfileDP.Profiles
import all ProfileDP.Game
import all ProfileDP.Semantics
import all ProfileDP.Program
import all ProfileDP.Main
import all ProfileDP.Solution

open Lean Elab Command

/- Prepared for a future run after compilation; not executed in this package. -/
elab "#audit_profile_dp" : command => do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut checked := 0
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
