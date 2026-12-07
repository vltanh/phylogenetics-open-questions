import IndelLikelihoodFlow.Solution

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let prefixes := [`IndelLikelihoodFlow, `IndelLikelihoodFlowChallenge]
  let permitted := [`Classical.choice, `propext, `Quot.sound]
  for (name, _) in env.constants.toList do
    if prefixes.any (·.isPrefixOf name) then
      let axioms ← liftCoreM <| collectAxioms name
      for axiomName in axioms do
        unless permitted.contains axiomName do
          throwError "{name} depends on {axiomName}"
