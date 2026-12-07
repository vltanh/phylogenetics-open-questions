import SubtreeNet.Solution

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let permitted := [`Classical.choice, `propext, `Quot.sound]
  for (name, _) in env.constants.toList do
    if (`SubtreeNet).isPrefixOf name then
      for axiom in ← liftCoreM (collectAxioms name) do
        unless permitted.contains axiom do
          throwError "{name} depends on {axiom}"
