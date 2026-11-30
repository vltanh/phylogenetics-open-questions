module

public meta import Lean.Elab.Command
import all TkfComposition.Defs
import all TkfComposition.Moments
import all TkfComposition.Inverse
import all TkfComposition.Jet
import all TkfComposition.Fibres
import all TkfComposition.Alphabet
import all TkfComposition.Length
import all TkfComposition.Joint
import all TkfComposition.NoInsertionDefs
import all TkfComposition.NoInsertion
import all TkfComposition.Main
import all TkfComposition.Solution

/- Future compiled audit; this file has not been run for the uncompiled draft.
   Every library and Solution declaration is checked, including auxiliaries.
   The independent Challenge is deliberately not imported. -/

open Lean Elab Command

elab "#auditTkfComposition" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array Name := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`TkfComposition).isPrefixOf m && m != `TkfComposition.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let axioms ← liftCoreM <| collectAxioms declaration
        if axioms.any (!allowed.contains ·) then bad := bad.push declaration
  unless bad.isEmpty do
    throwError m!"Unexpected axioms in: {bad}"
  logInfo m!"Audited {count} declarations; only the permitted standard axioms occur."

#auditTkfComposition
