import Lean.Elab.Command
import SplitMultiplicity.Defs
import SplitMultiplicity.BridgeCuts
import SplitMultiplicity.CyclePort
import SplitMultiplicity.Profile
import SplitMultiplicity.GraphInterface
import SplitMultiplicity.LeafSeparation
import SplitMultiplicity.Structural
import SplitMultiplicity.Solution

open Lean Elab Command

elab "#audit_all" : command => do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if (`SplitMultiplicity).isPrefixOf m && m != `SplitMultiplicity.Challenge then
      for c in d.constNames do
        let axioms ← liftCoreM <| collectAxioms c
        if axioms.any (!permitted.contains ·) then
          throwError m!"Nonstandard axioms in {c}: {axioms}"
        checked := checked + 1
  logInfo m!"Audited {checked} library and Solution declarations."

#audit_all
