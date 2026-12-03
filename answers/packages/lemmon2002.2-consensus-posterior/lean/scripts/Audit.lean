import Lean.Elab.Command
import ConsensusPosterior.Defs
import ConsensusPosterior.Likelihood
import ConsensusPosterior.Integral
import ConsensusPosterior.Probability
import ConsensusPosterior.Main
import ConsensusPosterior.Solution

open Lean Elab Command

/-- Audit the transitive axioms of the proof library and Solution. -/
elab "#audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut failures : Array Name := #[]
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`ConsensusPosterior).isPrefixOf moduleName &&
        moduleName != `ConsensusPosterior.Challenge then
      for declaration in moduleData.constNames do
        let axioms ← liftCoreM <| collectAxioms declaration
        checked := checked + 1
        if axioms.any (!allowed.contains ·) then
          failures := failures.push declaration
  unless checked > 0 do
    throwError "No local declarations were audited"
  unless failures.isEmpty do
    throwError m!"Unpermitted axioms found: {failures}"
  logInfo m!"Checked {checked} declarations; only standard axioms used."

#audit
