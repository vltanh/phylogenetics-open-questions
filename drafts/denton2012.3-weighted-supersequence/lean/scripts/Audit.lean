import Lean.Elab.Command
import TrivialAlignment.Defs
import TrivialAlignment.PartitionDefs
import TrivialAlignment.Partition
import TrivialAlignment.AlignmentDefs
import TrivialAlignment.Alignment
import TrivialAlignment.OptimizationDefs
import TrivialAlignment.Optimization
import TrivialAlignment.Saturation
import TrivialAlignment.Existence
import TrivialAlignment.Optimality
import TrivialAlignment.Main
import TrivialAlignment.Solution

/- Enforcing audit for the legacy, non-module library imports.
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
