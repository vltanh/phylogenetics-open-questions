module

public meta import Lean.Elab.Command
import all StochasticConsensus.Defs
import all StochasticConsensus.Projections
import all StochasticConsensus.Rigidity
import all StochasticConsensus.Transfer
import all StochasticConsensus.Empirical
import all StochasticConsensus.FiniteLaw
import all StochasticConsensus.Coupled
import all StochasticConsensus.TreeObstruction
import all StochasticConsensus.Solution

/-! Optional kernel axiom audit, prepared but not executed.
After a successful build, run `lake env lean scripts/Audit.lean`.
The Challenge is intentionally excluded: its placeholders are not proofs. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`StochasticConsensus).isPrefixOf m && m != `StochasticConsensus.Challenge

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
    if axs.any (!standardAxioms.contains ·) then
      bad := bad.push c
  logInfo m!"Audited {library.size} declarations from the library and independent Solution."
  unless bad.isEmpty do
    throwError m!"Non-standard axioms used by: {bad}"

end Audit

#audit
