module

public meta import Lean.Elab.Command
import all AffiliationMoments.Defs
import all AffiliationMoments.Basic
import all AffiliationMoments.Uniform
import all AffiliationMoments.AtomicDefs
import all AffiliationMoments.AtomicMoments
import all AffiliationMoments.Main
import all AffiliationMoments.Solution

open Lean Elab Command
namespace AffiliationMomentsAudit
meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`AffiliationMoments).isPrefixOf m && m != `AffiliationMoments.Challenge then
      for c in d.constNames do
        s := s.insert c
  return s

elab "#audit" : command => do
  let env ← getEnv
  let names := libraryConstants env
  let mut bad : Array Name := #[]
  for n in names do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (fun a => !permitted.contains a) then
      bad := bad.push n
      logInfo m!"{n}: {axs}"
  unless bad.isEmpty do
    throwError m!"Unpermitted axioms in {bad}"
  logInfo m!"All {names.size} library/Solution declarations passed transitive axiom inspection."

end AffiliationMomentsAudit
#audit
