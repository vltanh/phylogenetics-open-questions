module

public import LevelOneCounts.Defs

public section

namespace LevelOneCounts

open scoped BigOperators

theorem allocation_bound (n roles : ℕ) :
    Nat.card (Allocation n roles) ≤ (roles + 1) ^ n := by
  sorry

theorem gall_transition_bound (n : ℕ) :
    Nat.card (Allocation n 3) ≤ 4 ^ n := by
  sorry

theorem gall_state_bound (n : ℕ) :
    Nat.card (Allocation n 2) ≤ 3 ^ n := by
  sorry

theorem preprocessing_bound (n : ℕ) : n * 2 ^ n ≤ 4 ^ n := by
  sorry

end LevelOneCounts
