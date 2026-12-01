module

public meta import Lean.Elab.Command
import all ConsensusPosterior.Defs
import all ConsensusPosterior.Likelihood
import all ConsensusPosterior.Integral
import all ConsensusPosterior.Probability
import all ConsensusPosterior.Main
import all ConsensusPosterior.Solution

open Lean Elab Command

/-- Future runtime audit; it has not been executed for this draft. -/
elab "#audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut failures : Array Name := #[]
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`ConsensusPosterior).isPrefixOf moduleName &&
        moduleName != `ConsensusPosterior.Challenge then
      for declaration in moduleData.constNames do
        let axioms ← liftCoreM <| collectAxioms declaration
        checked := checked + 1
        if axioms.any (!allowed.contains ·) then
          failures := failures.push declaration
  unless failures.isEmpty do
    throwError m!"Unpermitted axioms found: {failures}"
  logInfo m!"Checked {checked} declarations; only standard axioms used."

#audit
