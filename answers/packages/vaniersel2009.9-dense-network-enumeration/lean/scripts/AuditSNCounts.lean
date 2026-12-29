module

public meta import Lean.Elab.Command
import all DenseEnumeration.Results
import all DenseEnumeration.Solution

open Lean Elab Command

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    `DenseEnumeration.laminar,
    `DenseEnumeration.sn_count,
    `DenseEnumeration.home_choice_bound,
    `DenseEnumeration.side_candidates,
    `DenseEnumerationChallenge.laminar,
    `DenseEnumerationChallenge.sn_count,
    `DenseEnumerationChallenge.home_choice_bound,
    `DenseEnumerationChallenge.side_candidates]
  for target in targets do
    for axiomName in ← liftCoreM (collectAxioms target) do
      unless allowed.contains axiomName do
        throwError m!"{target} uses {axiomName}"
    logInfo m!"Checked axioms for {target}"
