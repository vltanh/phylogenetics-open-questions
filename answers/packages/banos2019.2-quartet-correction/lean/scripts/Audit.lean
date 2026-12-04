module

public meta import Lean.Elab.Command
import all QuartetCorrection.Defs
import all QuartetCorrection.Solution

open Lean Elab Command

/-- Enforce the axiom policy on all definitions and proofs, including private helpers.
The Challenge's deliberate proof placeholders are outside this audit. -/
elab "#audit_quartet_correction" : command => do
  let env ← getEnv
  let modules : List Name := [`QuartetCorrection.Defs, `QuartetCorrection.Solution]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    if modules.contains moduleName then
      for declaration in data.constNames do
        let axioms ← liftCoreM <| collectAxioms declaration
        let violations := axioms.filter fun axiomName => !permitted.contains axiomName
        unless violations.isEmpty do
          throwError m!"{declaration} depends on nonstandard axioms {violations}"
        checked := checked + 1
  if checked == 0 then
    throwError "The QuartetCorrection modules had no declarations to audit."
  logInfo m!"Checked {checked} QuartetCorrection declarations with only standard axioms."

#audit_quartet_correction
