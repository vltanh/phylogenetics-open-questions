module

public meta import Lean.Elab.Command
import all BinaryNCM.Defs
import all BinaryNCM.Parsimony
import all BinaryNCM.Box
import all BinaryNCM.Certificates
import all BinaryNCM.Bounds
import all BinaryNCM.Main
import all BinaryNCM.Solution

/-! Check axiom dependencies of the implementation and Solution declarations. -/
open Lean Elab Command

elab "#audit_binary_ncm" : command => do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`BinaryNCM).isPrefixOf m && m != `BinaryNCM.Challenge then
      for c in d.constNames do
        count := count + 1
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!permitted.contains ·) then bad := bad.push c
  unless bad.isEmpty do
    throwError m!"Nonstandard axiom dependency in: {bad}"
  logInfo m!"Audited {count} declarations: standard axioms only."

#audit_binary_ncm
