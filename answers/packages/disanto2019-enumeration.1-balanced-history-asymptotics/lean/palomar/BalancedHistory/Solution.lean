import BalancedHistory.Main

namespace BalancedHistoryChallenge
open BalancedHistory Finset

theorem power_sum_lower (k p : ℕ) :
    k ^ (p + 1) ≤ (p + 1) * ∑ j ∈ range k, (j + 1) ^ p := by
  exact BalancedHistory.power_sum_lower k p

theorem power_sum_upper (K s p : ℕ) :
    (p + 1) * ∑ j ∈ range K, (j + s) ^ p ≤ (K + s) ^ (p + 1) := by
  exact BalancedHistory.power_sum_upper K s p

theorem hook_heap_lower (t : Tree) (k : ℕ) :
    k ^ nodes t ≤ hook t * heapCount t k := by
  exact BalancedHistory.hook_heap_lower t k

theorem perfect_hook_heap_upper (t K : ℕ) :
    hook (perfect t) * heapCount (perfect t) K ≤ (K + t) ^ nodes (perfect t) := by
  exact BalancedHistory.perfect_hook_heap_upper t K

theorem perfect_hook_succ (t : ℕ) :
    hook (perfect (t + 1)) = (2 ^ (t + 1) - 1) * hook (perfect t) ^ 2 := by
  exact BalancedHistory.perfect_hook_succ t

theorem eq_of_above_of_depth_eq (t : Tree) (u a b : Node t)
    (ha : Above t a u) (hb : Above t b u) (hd : depth t a = depth t b) : a = b := by
  exact BalancedHistory.eq_of_above_of_depth_eq t u a b ha hb hd

theorem history_le_heap (h : ℕ) : historyCount (perfect h) ≤ heapCount (perfect h) h := by
  exact BalancedHistory.history_le_heap h

theorem heap_cut_upper (c t K : ℕ) :
    heapCount (perfect (t + c)) K ≤
      K ^ nodes (perfect c) * (heapCount (perfect t) K) ^ leaves (perfect c) := by
  exact BalancedHistory.heap_cut_upper c t K

theorem forest_history_embedding (c t : ℕ) :
    Nonempty (ForestHeap c t (c + 1) ↪ History (perfect (t + c))) := by
  exact BalancedHistory.forest_history_embedding c t

theorem forest_heap_le_history (c t : ℕ) :
    heapCount (perfect t) (c + 1) ^ (2 ^ c) ≤ historyCount (perfect (t + c)) := by
  exact BalancedHistory.forest_heap_le_history c t

theorem balanced_history_lower (c t : ℕ) :
    (c + 1) ^ ((2 ^ t - 1) * 2 ^ c) ≤
      hook (perfect t) ^ (2 ^ c) * historyCount (perfect (t + c)) := by
  exact BalancedHistory.balanced_history_lower c t

theorem balanced_history_upper (c t : ℕ) :
    hook (perfect t) ^ (2 ^ c) * historyCount (perfect (t + c)) ≤
      (t + c) ^ (2 ^ c - 1) * (t + c + t) ^ ((2 ^ t - 1) * 2 ^ c) := by
  exact BalancedHistory.balanced_history_upper c t

theorem balanced_history_sandwich (c t : ℕ) :
    ((c + 1) ^ ((2 ^ t - 1) * 2 ^ c) ≤
      hook (perfect t) ^ (2 ^ c) * historyCount (perfect (t + c))) ∧
    (hook (perfect t) ^ (2 ^ c) * historyCount (perfect (t + c)) ≤
      (t + c) ^ (2 ^ c - 1) * (t + c + t) ^ ((2 ^ t - 1) * 2 ^ c)) := by
  exact BalancedHistory.balanced_history_sandwich c t

end BalancedHistoryChallenge
