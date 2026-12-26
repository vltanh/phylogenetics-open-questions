module

public meta import Lean.Elab.Command
import all TrivialAlignment.Defs
import all TrivialAlignment.PartitionDefs
import all TrivialAlignment.Partition
import all TrivialAlignment.AlignmentDefs
import all TrivialAlignment.Alignment
import all TrivialAlignment.OptimizationDefs
import all TrivialAlignment.Optimization
import all TrivialAlignment.Saturation
import all TrivialAlignment.Existence
import all TrivialAlignment.Optimality
import all TrivialAlignment.Main
import all TrivialAlignment.Solution

/- Future compiled audit; this file has not been run for the uncompiled draft.
   Every library and Solution declaration is checked, including auxiliaries.
   The independent Challenge is deliberately not imported. -/

open Lean Elab Command

elab "#auditTrivialAlignment" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array Name := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`TrivialAlignment).isPrefixOf m && m != `TrivialAlignment.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let axioms ← liftCoreM <| collectAxioms declaration
        if axioms.any (!allowed.contains ·) then bad := bad.push declaration
  unless bad.isEmpty do
    throwError m!"Unexpected axioms in: {bad}"
  logInfo m!"Audited {count} declarations; only the permitted standard axioms occur."

#auditTrivialAlignment
