import Lean.Elab.Command
import TkfComposition.Defs
import TkfComposition.Moments
import TkfComposition.Inverse
import TkfComposition.Jet
import TkfComposition.Fibres
import TkfComposition.Alphabet
import TkfComposition.Length
import TkfComposition.Joint
import TkfComposition.NoInsertionDefs
import TkfComposition.NoInsertion
import TkfComposition.Main
import TkfComposition.Solution

/- Compiled dependency audit.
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
