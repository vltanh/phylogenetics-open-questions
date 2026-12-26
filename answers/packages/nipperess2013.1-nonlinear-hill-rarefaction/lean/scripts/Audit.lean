module

public meta import Lean.Elab.Command
import all HillRarefaction.Defs
import all HillRarefaction.Main
import all HillRarefaction.PackedDefs
import all HillRarefaction.Packed
import all HillRarefaction.ConditionedDefs
import all HillRarefaction.Conditioned
import all HillRarefaction.Solution

open Lean Elab Command

/-! Enforce the permitted axioms throughout the proof library and Solution. -/
elab "#auditHillRarefaction" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`HillRarefaction).isPrefixOf m && m != `HillRarefaction.Challenge then
      for n in d.constNames do
        let axs ← liftCoreM <| collectAxioms n
        unless axs.all (allowed.contains ·) do
          throwError "Disallowed axiom dependency at {n}: {axs}"
        checked := checked + 1
  logInfo m!"Audited {checked} declarations: only permitted standard axioms."

#auditHillRarefaction
