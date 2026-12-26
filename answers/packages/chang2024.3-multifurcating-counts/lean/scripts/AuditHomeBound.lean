module

public meta import Lean.Elab.Command
import all MultifurcatingCounts.Results
import all MultifurcatingCounts.Solution

open Lean Elab Command

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for target in [`MultifurcatingCounts.home_bound, `MultifurcatingCountsChallenge.home_bound] do
    for axiomName in ← liftCoreM (collectAxioms target) do
      unless allowed.contains axiomName do
        throwError m!"{target} uses {axiomName}"
    logInfo m!"Checked axioms for {target}"
