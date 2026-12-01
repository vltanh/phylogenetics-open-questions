module

public meta import Lean.Elab.Command
import all MisaCherry.Defs
import all MisaCherry.Main
import all MisaCherry.Chebyshev
import all MisaCherry.Sampling
import all MisaCherry.Collisions
import all MisaCherry.Solution

/-!
Enforcing axiom audit, to run after building: lake env lean scripts/Audit.lean
This script has not been executed for the source-reviewed draft. It imports every
library module with proof visibility, never imports the independent Challenge,
and fails if any library or Solution declaration reaches a nonstandard axiom.
-/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`MisaCherry).isPrefixOf m && m != `MisaCherry.Challenge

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
    let axioms ← liftCoreM <| collectAxioms c
    if axioms.any (!standardAxioms.contains ·) then
      bad := bad.push c
      logError m!"{c}: nonstandard axiom dependency among {axioms}"
  unless bad.isEmpty do
    throwError m!"Axiom audit failed for {bad.size} declarations: {bad}"
  logInfo m!"Audited {library.size} library/Solution declarations; only standard axioms occur."

end Audit

#audit
