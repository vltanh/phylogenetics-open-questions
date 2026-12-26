import BalancedHistory.Lower

namespace BalancedHistory

theorem perfect_hook_succ (t : ℕ) :
    hook (perfect (t + 1)) = (2 ^ (t + 1) - 1) * hook (perfect t) ^ 2 := by
  have hn : nodes (perfect t) + nodes (perfect t) + 1 = 2 ^ (t + 1) - 1 := by
    simpa only [perfect, nodes] using perfect_nodes (t + 1)
  simp only [perfect, hook, hn, pow_two]
  ring

theorem balanced_history_lower (c t : ℕ) :
    (c + 1) ^ ((2 ^ t - 1) * 2 ^ c) ≤
      hook (perfect t) ^ (2 ^ c) * historyCount (perfect (t + c)) := by
  have hh := Nat.pow_le_pow_left (hook_heap_lower (perfect t) (c + 1)) (2 ^ c)
  calc
    _ ≤ hook (perfect t) ^ (2 ^ c) * heapCount (perfect t) (c + 1) ^ (2 ^ c) := by
      simpa only [perfect_nodes, mul_pow, ← pow_mul] using hh
    _ ≤ _ := Nat.mul_le_mul_left _ (forest_heap_le_history c t)

theorem balanced_history_upper (c t : ℕ) :
    hook (perfect t) ^ (2 ^ c) * historyCount (perfect (t + c)) ≤
      (t + c) ^ (2 ^ c - 1) * (t + c + t) ^ ((2 ^ t - 1) * 2 ^ c) := by
  have hc := (history_le_heap (t + c)).trans (heap_cut_upper c t (t + c))
  have hp := Nat.pow_le_pow_left (perfect_hook_heap_upper t (t + c)) (2 ^ c)
  calc
    _ ≤ hook (perfect t) ^ (2 ^ c) *
        ((t + c) ^ nodes (perfect c) * heapCount (perfect t) (t + c) ^ leaves (perfect c)) :=
      Nat.mul_le_mul_left _ hc
    _ = (t + c) ^ (2 ^ c - 1) *
        (hook (perfect t) * heapCount (perfect t) (t + c)) ^ (2 ^ c) := by
      rw [perfect_nodes, perfect_leaves, mul_pow]
      ring
    _ ≤ (t + c) ^ (2 ^ c - 1) *
        ((t + c + t) ^ nodes (perfect t)) ^ (2 ^ c) := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [← pow_mul, perfect_nodes]

/-- Exact finite lower and upper bounds. With n=2^(t+c), b=2^t and
z=2^c, their logarithms differ by o(n) when b is of order t+c. -/
theorem balanced_history_sandwich (c t : ℕ) :
    ((c + 1) ^ ((2 ^ t - 1) * 2 ^ c) ≤
      hook (perfect t) ^ (2 ^ c) * historyCount (perfect (t + c))) ∧
    (hook (perfect t) ^ (2 ^ c) * historyCount (perfect (t + c)) ≤
      (t + c) ^ (2 ^ c - 1) * (t + c + t) ^ ((2 ^ t - 1) * 2 ^ c)) :=
  ⟨balanced_history_lower c t, balanced_history_upper c t⟩

end BalancedHistory
