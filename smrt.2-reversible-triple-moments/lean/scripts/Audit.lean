module

public meta import Lean.Elab.Command
import all ReversibleTriples.Defs
import all ReversibleTriples.Integrals
import all ReversibleTriples.Spectral
import all ReversibleTriples.Main
import all ReversibleTriples.Solution

/-! Optional kernel dependency audit, prepared but not executed.
Run `lake env lean scripts/Audit.lean` after compiling the library and Solution.
The independent Challenge is deliberately not imported. -/

open Lean Elab Command

namespace ReversibleTriplesAudit

meta def permittedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def projectConstants (env : Environment) : NameSet := Id.run do
  let mut found : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`ReversibleTriples).isPrefixOf m && m != `ReversibleTriples.Challenge then
      for n in data.constNames do
        found := found.insert n
  return found

elab "#audit_reversible_triples" : command => do
  let env ← getEnv
  let constants := projectConstants env
  let mut bad : Array Name := #[]
  for n in constants do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!permittedAxioms.contains ·) then
      bad := bad.push n
      logError m!"{n}: unexpected axiom dependencies {axs}"
  unless bad.isEmpty do
    throwError m!"Dependency audit failed for {bad.size} declarations"
  logInfo m!"Checked {constants.size} project declarations; only standard axioms occur."

end ReversibleTriplesAudit

#audit_reversible_triples
