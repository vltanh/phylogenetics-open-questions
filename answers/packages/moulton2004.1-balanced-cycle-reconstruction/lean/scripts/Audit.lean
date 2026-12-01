module

public meta import Lean.Elab.Command
import all BalancedCycles.Defs
import all BalancedCycles.Words
import all BalancedCycles.Routing
import all BalancedCycles.Main
import all BalancedCycles.Stability
import all BalancedCycles.StabilityTree
import all BalancedCycles.Solution

/-! Prospective enforcing audit. This script has not been executed. -/
open Lean Elab Command

elab "#audit_balanced_cycles" : command => do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``BalancedCyclesChallenge.route_realizes,
    ``BalancedCyclesChallenge.balanced_cover_cut_lower,
    ``BalancedCyclesChallenge.score_edge_expansion,
    ``BalancedCyclesChallenge.balanced_cycle_reconstruction,
    ``BalancedCyclesChallenge.flow_le_routed_pair,
    ``BalancedCyclesChallenge.tree_stability]
  for n in targets do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    unless axs.all (allowed.contains ·) do
      throwError m!"Unpermitted axiom dependency for {n}: {axs}"

#audit_balanced_cycles
