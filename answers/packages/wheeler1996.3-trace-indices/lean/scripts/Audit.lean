module

public meta import Lean.Elab.Command
import all TraceIndices.Core
import all TraceIndices.Solution

open Lean Elab Command

elab "#audit_trace_indices" : command => do
  let env ← getEnv
  let modules := [`TraceIndices.Core, `TraceIndices.Solution]
  let standardAxioms := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for moduleName in modules do
    let some index := env.getModuleIdx? moduleName
      | throwError m!"Missing module {moduleName}"
    for decl in env.header.moduleData[index.toNat]!.constNames do
      let used ← liftCoreM <| collectAxioms decl
      unless used.all standardAxioms.contains do
        throwError m!"{decl} depends on axioms outside the standard list: {used}"
      checked := checked + 1
  logInfo m!"Axiom audit passed for {checked} declarations."

#audit_trace_indices
