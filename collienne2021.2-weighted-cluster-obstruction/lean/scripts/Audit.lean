import Lean.Elab.Command
import WeightedCluster.Solution

/-! Prospective enforcing audit for all Palomar targets and their dependencies.
Run after compilation. It has not been executed for this draft. -/
open Lean Elab Command

elab "#audit_weighted_cluster" : command => do
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``WeightedClusterChallenge.valid_P,
    ``WeightedClusterChallenge.valid_Q,
    ``WeightedClusterChallenge.valid_H,
    ``WeightedClusterChallenge.valid_I,
    ``WeightedClusterChallenge.contains_P,
    ``WeightedClusterChallenge.contains_Q,
    ``WeightedClusterChallenge.preserving_walk,
    ``WeightedClusterChallenge.shortcut_walk,
    ``WeightedClusterChallenge.preserving_counts,
    ``WeightedClusterChallenge.preserving_lower,
    ``WeightedClusterChallenge.preserving_exact,
    ``WeightedClusterChallenge.obstruction_of_gap,
    ``WeightedClusterChallenge.high_weight_cluster_failure,
    ``WeightedClusterChallenge.additive_gap,
    ``WeightedClusterChallenge.arbitrarily_large_gap,
    ``WeightedClusterChallenge.ratio_bound]
  for n in targets do
    let axs ← liftCoreM <| collectAxioms n
    unless axs.all permitted.contains do
      throwError m!"Unexpected axiom dependency for {n}: {axs}"
    logInfo m!"{n}: {axs}"
  logInfo m!"All {targets.length} targets passed the enforcing axiom audit."

#audit_weighted_cluster
