module

public meta import Lean.Elab.Command
import all PartitionIE.Defs
import all PartitionIE.Core
import all TripletMin.Defs
import all TripletMin.Main
import all TripletMin.Solution

/-!
Future axiom-dependency audit. Not executed during preparation of this draft.
Run after a successful build with `lake env lean scripts/Audit.lean`.
Imports deliberately exclude the independent Challenge and its placeholders.
-/

open Lean Elab Command

namespace Audit

meta def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`PartitionIE).isPrefixOf m ||
    ((`TripletMin).isPrefixOf m && m != `TripletMin.Challenge)

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

elab "#audit" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!allowed.contains ·) then bad := bad.push c
  unless bad.isEmpty do
    throwError m!"Non-standard dependencies found: {bad}"
  logInfo m!"Checked {library.size} declarations: standard axioms only."

end Audit

#audit
