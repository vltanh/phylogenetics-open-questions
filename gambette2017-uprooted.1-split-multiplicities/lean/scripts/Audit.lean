module

public meta import Lean.Elab.Command
import all SplitMultiplicity.Defs
import all SplitMultiplicity.BridgeCuts
import all SplitMultiplicity.CyclePort
import all SplitMultiplicity.Profile
import all SplitMultiplicity.GraphInterface
import all SplitMultiplicity.LeafSeparation
import all SplitMultiplicity.Structural
import all SplitMultiplicity.Solution

open Lean Elab Command

elab "#audit_all" : command => do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`SplitMultiplicity).isPrefixOf m && m != `SplitMultiplicity.Challenge then
      for c in d.constNames do
        let axioms ← liftCoreM <| collectAxioms c
        if axioms.any (!permitted.contains ·) then
          throwError m!"Nonstandard axioms in {c}: {axioms}"
        checked := checked + 1
  logInfo m!"Audited {checked} library and Solution declarations."

#audit_all
