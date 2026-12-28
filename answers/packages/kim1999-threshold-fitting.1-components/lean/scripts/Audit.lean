module

public meta import Lean.Elab.Command
import all ThresholdFit.Defs
import all ThresholdFit.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    `ThresholdFitChallenge.long_pair_bound,
    `ThresholdFitChallenge.fixed_cutoff_matches_full_loss,
    `ThresholdFitChallenge.component_budget,
    `ThresholdFitChallenge.forest_path_budget,
    `ThresholdFitChallenge.strict_forest_path_slack]
  let mut seen : NameSet := {}
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`ThresholdFit).isPrefixOf moduleName then
      for declaration in moduleData.constNames do
        unless seen.contains declaration do
          seen := seen.insert declaration
          for axiomName in ← liftCoreM (collectAxioms declaration) do
            unless allowed.contains axiomName do
              throwError m!"{declaration} uses {axiomName}"
  for target in targets do
    unless seen.contains target do throwError m!"Missing target {target}"
  logInfo "The threshold fitting solution uses only the standard Lean axioms."
