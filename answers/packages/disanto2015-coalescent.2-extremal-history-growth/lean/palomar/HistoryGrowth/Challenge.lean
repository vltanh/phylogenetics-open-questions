import HistoryGrowth.Defs

namespace HistoryGrowthChallenge
open HistoryGrowth
open Finset

-- Lemma 3.1
theorem power_sum_lower (k p : ℕ) :
    k ^ (p + 1) ≤ (p + 1) * ∑ j ∈ range k, (j + 1) ^ p := by
  sorry

-- Lemma 3.2
theorem hook_heap_lower (t : Tree) (k : ℕ) :
    k ^ nodes t ≤ hook t * heapCount t k := by
  sorry

-- Lemma 3.3, existence
theorem exists_balanced (n : ℕ) (hn : 1 ≤ n) :
    ∃ t : Tree, leaves t = n ∧ Balanced t := by
  sorry

-- Lemma 3.3, bound
theorem balanced_hook_upper (t : Tree) (ht : Balanced t) :
    leaves t * hook t ≤ 4 ^ nodes t := by
  sorry

-- Lemma 3.4, injection
theorem heap_history_embedding (t : Tree) (k : ℕ) :
    Nonempty (Heap t (k + 1) ↪ History (stem t k)) := by
  sorry

-- Lemma 3.4, cardinality
theorem heap_le_history_stem (t : Tree) (k : ℕ) :
    heapCount t (k + 1) ≤ historyCount (stem t k) := by
  sorry

-- Theorem 2.1, explicit construction
theorem balanced_stem_lower (t : Tree) (ht : Balanced t) (k : ℕ) :
    leaves t * (k + 1) ^ nodes t ≤ 4 ^ nodes t * historyCount (stem t k) := by
  sorry

-- Theorem 2.1
theorem finite_construction (b k : ℕ) (hb : 1 ≤ b) :
    ∃ t : Tree, leaves t = b + k ∧
      b * (k + 1) ^ (b - 1) ≤ 4 ^ (b - 1) * historyCount t := by
  sorry

-- Theorem 2.2, lower side
theorem uniform_large_exponent (r n : ℕ) (hr : 3 ≤ r) (hn : (4 * r) ^ r ≤ n) :
    ∃ t : Tree, leaves t = n ∧
      n ^ ((r - 2) * (n - 1)) ≤ historyCount t ^ r := by
  sorry

-- Theorem 2.2, upper side
theorem uniform_upper (t : Tree) :
    historyCount t ≤ (leaves t - 1) ^ (leaves t - 1) := by
  sorry

-- Theorem 2.2, combined finite form
theorem leading_exponent_certificate :
    (∀ t : Tree, historyCount t ≤ (leaves t - 1) ^ (leaves t - 1)) ∧
    (∀ r n : ℕ, 3 ≤ r → (4 * r) ^ r ≤ n →
      ∃ t : Tree, leaves t = n ∧
        n ^ ((r - 2) * (n - 1)) ≤ historyCount t ^ r) := by
  sorry

end HistoryGrowthChallenge
