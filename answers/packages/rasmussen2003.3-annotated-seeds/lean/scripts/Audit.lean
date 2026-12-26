import AnnotatedSeeds.Solution

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let permitted := [`Classical.choice, `propext, `Quot.sound]
  for (name, _) in env.constants.toList do
    if (`AnnotatedSeeds).isPrefixOf name || (`AnnotatedSeedsChallenge).isPrefixOf name then
      for axiomName in ← liftCoreM (collectAxioms name) do
        unless permitted.contains axiomName do
          throwError "{name} depends on {axiomName}"
