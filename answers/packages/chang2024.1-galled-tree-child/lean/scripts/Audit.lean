module

public meta import Lean.Elab.Command
import all GalledTreeChild.Bounds
import all GalledTreeChild.Coefficients
import all GalledTreeChild.Defs

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    `GalledTreeChild.reticulations_lt_leaves,
    `GalledTreeChild.cell_zero_of_le,
    `GalledTreeChild.formula_zero_of_le,
    `GalledTreeChild.cell_eq_formula_of_le]
  let mut seen : NameSet := {}
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`GalledTreeChild).isPrefixOf moduleName then
      for declaration in moduleData.constNames do
        unless seen.contains declaration do
          seen := seen.insert declaration
          for axiomName in ← liftCoreM (collectAxioms declaration) do
            unless allowed.contains axiomName do
              throwError m!"{declaration} uses {axiomName}"
  for target in targets do
    unless seen.contains target do throwError m!"Missing target {target}"
  logInfo "The galled tree-child library uses only the standard Lean axioms."
