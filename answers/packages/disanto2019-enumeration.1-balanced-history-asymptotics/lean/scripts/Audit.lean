import Lean.Elab.Command
import BalancedHistory.Main
import BalancedHistory.Solution

#print axioms BalancedHistory.power_sum_lower
#print axioms BalancedHistoryChallenge.power_sum_lower
#print axioms BalancedHistory.power_sum_upper
#print axioms BalancedHistoryChallenge.power_sum_upper
#print axioms BalancedHistory.hook_heap_lower
#print axioms BalancedHistoryChallenge.hook_heap_lower
#print axioms BalancedHistory.perfect_hook_heap_upper
#print axioms BalancedHistoryChallenge.perfect_hook_heap_upper
#print axioms BalancedHistory.perfect_hook_succ
#print axioms BalancedHistoryChallenge.perfect_hook_succ
#print axioms BalancedHistory.eq_of_above_of_depth_eq
#print axioms BalancedHistoryChallenge.eq_of_above_of_depth_eq
#print axioms BalancedHistory.history_le_heap
#print axioms BalancedHistoryChallenge.history_le_heap
#print axioms BalancedHistory.heap_cut_upper
#print axioms BalancedHistoryChallenge.heap_cut_upper
#print axioms BalancedHistory.forest_history_embedding
#print axioms BalancedHistoryChallenge.forest_history_embedding
#print axioms BalancedHistory.forest_heap_le_history
#print axioms BalancedHistoryChallenge.forest_heap_le_history
#print axioms BalancedHistory.balanced_history_lower
#print axioms BalancedHistoryChallenge.balanced_history_lower
#print axioms BalancedHistory.balanced_history_upper
#print axioms BalancedHistoryChallenge.balanced_history_upper
#print axioms BalancedHistory.balanced_history_sandwich
#print axioms BalancedHistoryChallenge.balanced_history_sandwich

open Lean Elab Command

elab "#auditBalancedHistory" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`BalancedHistory).isPrefixOf moduleName && moduleName != `BalancedHistory.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditBalancedHistory
