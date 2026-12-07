module

public meta import Lean.Elab.Command
import all WeightedFit.Attachment
import all WeightedFit.Balanced
import all WeightedFit.Basic
import all WeightedFit.Defs
import all WeightedFit.Fibre
import all WeightedFit.Geometry
import all WeightedFit.Main
import all WeightedFit.Matched
import all WeightedFit.Score
import all WeightedFit.Seven
import all WeightedFit.Symmetry
import all WeightedFit.Unequal
import all WeightedFit.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let checkedTargets : List Name := [
    `WeightedFitChallenge.weightedFit_one_iff,
    `WeightedFitChallenge.fibre_positive_iff,
    `WeightedFitChallenge.fibre_profile,
    `WeightedFitChallenge.fibre_homothetic_iff,
    `WeightedFitChallenge.fibre_fit_one,
    `WeightedFitChallenge.cat_rigid_unequal,
    `WeightedFitChallenge.cat_rigid_left_unequal,
    `WeightedFitChallenge.bal_rigid_unequal,
    `WeightedFitChallenge.cat_rigid_matched,
    `WeightedFitChallenge.balanced_weights_iff,
    `WeightedFitChallenge.balanced_fit_one_iff,
    `WeightedFitChallenge.seven_weights_iff,
    `WeightedFitChallenge.seven_fit_one_iff,
    `WeightedFitChallenge.internal_attachment_recover,
    `WeightedFitChallenge.pendant_attachment_recover]
  let mut seen : NameSet := {}
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`WeightedFit).isPrefixOf moduleName then
      for declaration in moduleData.constNames do
        unless seen.contains declaration do
          seen := seen.insert declaration
          for axiomName in ← liftCoreM (collectAxioms declaration) do
            unless allowed.contains axiomName do
              throwError m!"{declaration} uses {axiomName}"
  for target in checkedTargets do
    unless seen.contains target do throwError m!"Missing solution target {target}"
  logInfo m!"Checked {seen.size} declarations, including {checkedTargets.length} targets."
