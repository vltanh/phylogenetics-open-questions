module

public meta import Lean.Elab.Command
import all MultistateLikelihood.Forest
import all MultistateLikelihood.Mixture
import all MultistateLikelihood.Main
import all MultistateLikelihood.Solution

/-! Audit every declaration of the proof library and Solution, including private
auxiliary declarations. `import all` makes the proof bodies visible under Lean's
module system. The standalone Challenge is deliberately not imported. -/

open Lean Elab Command

namespace MultistateLikelihoodAudit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_multistate" : command => do
  let env ← getEnv
  let mut names : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`MultistateLikelihood).isPrefixOf m && m != `MultistateLikelihood.Challenge then
      for c in d.constNames do
        names := names.insert c
  let mut bad : Array Name := #[]
  for c in names do
    let axioms ← liftCoreM <| collectAxioms c
    if axioms.any (!standardAxioms.contains ·) then
      bad := bad.push c
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms used by: {bad}"
  logInfo m!"PASS: {names.size} library/Solution declarations use only propext, Classical.choice, Quot.sound."

end MultistateLikelihoodAudit

#audit_multistate
