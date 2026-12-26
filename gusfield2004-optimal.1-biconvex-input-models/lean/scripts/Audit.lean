module

public meta import Lean.Elab.Command
import all BiconvexInput.Defs
import all BiconvexInput.Graphs
import all BiconvexInput.Queries
import all BiconvexInput.Main
import all BiconvexInput.Solution

/-! Run after a future build. Rejects any dependency outside the standard
Lean axioms, including any accidental proof admission. It has not been run
as part of this uncompiled draft. -/

open Lean Elab Command

elab "#auditBiconvexInput" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut names : NameSet := {}
  for m, d in env.header.moduleNames, env.header.moduleData do
    if (`BiconvexInput).isPrefixOf m && m != `BiconvexInput.Challenge then
      for n in d.constNames do
        names := names.insert n
  let mut bad : Array Name := #[]
  for n in names do
    let axioms ← liftCoreM <| collectAxioms n
    if axioms.any (!allowed.contains ·) then
      bad := bad.push n
  unless bad.isEmpty do
    throwError m!"Nonstandard dependencies: {bad}"
  logInfo m!"Audited {names.size} library/Solution declarations; standard axioms only."

#auditBiconvexInput
