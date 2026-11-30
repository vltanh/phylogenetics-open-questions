module

public meta import Lean.Elab.Command
import all BalancedDeletion.Defs
import all BalancedDeletion.Balance
import all BalancedDeletion.Dynamics
import all BalancedDeletion.Cycle
import all BalancedDeletion.Boundary
import all BalancedDeletion.Main
import all BalancedDeletion.Solution

/-! Run after a future build with `lake env lean scripts/Audit.lean`.
This script has not been executed for the source-reviewed draft. Challenge is
intentionally not imported: its theorem holes are not part of the solution.
The module-aware traversal follows the reference repository audit pattern. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut names : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`BalancedDeletion).isPrefixOf m && m != `BalancedDeletion.Challenge then
      for c in d.constNames do
        names := names.insert c
  return names

elab "#audit" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  logInfo m!"Inspected {library.size} library and Solution declarations."
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms or admissions found in: {bad}"
  logInfo "All inspected declarations use only permitted standard axioms."

end Audit

#audit
