import Lean.Elab.Command
import StiefelContainment.Defs
import StiefelContainment.FiniteWitness
import StiefelContainment.RankTwo
import StiefelContainment.Triplets
import StiefelContainment.Phylogenetics
import StiefelContainment.Main
import StiefelContainment.Solution

open Lean Elab Command

namespace StiefelContainmentAudit

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_stiefel" : command => do
  let env ← getEnv
  let mut constants : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`StiefelContainment).isPrefixOf m && m != `StiefelContainment.Challenge then
      for c in d.constNames do
        constants := constants.insert c
  let mut bad : Array Name := #[]
  for c in constants do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!allowed.contains ·) then bad := bad.push c
  unless bad.isEmpty do
    throwError m!"Nonstandard axiom dependencies: {bad}"
  if constants.size == 0 then
    throwError "No project declarations were audited."
  logInfo m!"Checked {constants.size} declarations: only permitted standard axioms."

end StiefelContainmentAudit

#audit_stiefel
