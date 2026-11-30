import RootedArcAddition.Solution
import Lean.Elab.Command

open Lean Elab Command

elab "#audit" : command => do
  let names := [``RootedArcAdditionChallenge.ordered_antichain_lower_bound,
    ``RootedArcAdditionChallenge.fischer_francis_counterexample,
    ``RootedArcAdditionChallenge.counterexample_is_binary]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axioms ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axioms}"
    unless axioms.all (fun a => allowed.contains a) do
      throwError m!"nonstandard axioms in {n}: {axioms}"

#audit
