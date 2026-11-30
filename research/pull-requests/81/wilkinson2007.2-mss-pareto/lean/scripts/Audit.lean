module

public meta import Lean.Elab.Command
import all MSSPareto.Defs
import all MSSPareto.Data
import all MSSPareto.Certificate
import all MSSPareto.Main
import all MSSPareto.Weights
import all MSSPareto.Solution

open Lean Elab Command

/-- Future kernel dependency audit; not executed in this draft session. -/
elab "#audit_mss" : command => do
  let permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let roots : List Name := [
    ``MSSPareto.tree_covered, ``MSSPareto.table_join, ``MSSPareto.table_dual,
    ``MSSParetoChallenge.all_tree_gap, ``MSSParetoChallenge.exact_optimizer,
    ``MSSParetoChallenge.pareto_counterexample,
    ``MSSParetoChallenge.starred_counterexample,
    ``MSSParetoChallenge.rooted_exact_optimizer,
    ``MSSParetoChallenge.exact_weight_cone,
    ``MSSParetoChallenge.exact_unique_weight_cone,
    ``MSSParetoChallenge.target_distance_bound]
  for name in roots do
    let axs ← liftCoreM <| collectAxioms name
    logInfo m!"{name}: {axs}"
    unless axs.all (permitted.contains ·) do
      throwError m!"Unexpected dependency in {name}: {axs}"

#audit_mss
