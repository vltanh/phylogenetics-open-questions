module

public import LocalAlignmentRegions.Main

@[expose] public section

namespace LocalAlignmentRegionsChallenge

open LocalAlignmentRegions

/-- Theorem 1, value and markers. Every optimum pairs all marker occurrences. -/
theorem compact_formula {k : ℕ} (hk : 1 ≤ k) (s : Scores k) (h : AnchorScores s) :
    (∃ path, Optimal s path) ∧
    (∀ path, Optimal s path →
      value s path = compactScore s ∧ pairCount path none none = (pairs k).length + 1) := by
  exact LocalAlignmentRegions.compact_formula hk s h

/-- Theorem 1, uniqueness and all subsets. Distinct subsets give different summaries. -/
theorem every_subset_has_cell {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin k × Fin k))
    (ordered : ∀ p ∈ S, p.1 ≤ p.2) :
    (∃ s, ScoreCell S s) ∧
    ∀ s, ScoreCell S s →
      ∃ path, Optimal s path ∧ Selects S path ∧
        ∀ other, Optimal s other → SameSummary path other := by
  exact LocalAlignmentRegions.every_subset_has_cell hk S ordered

/-- The number of independently toggled pairs and the two input lengths. -/
theorem input_lengths (k : ℕ) :
    (pairs k).length = k * (k + 1) / 2 ∧
    (leftWord k).length = 2 * (pairs k).length + 1 ∧
    (rightWord k).length = 2 * (pairs k).length + 1 := by
  exact LocalAlignmentRegions.input_lengths k

/-- Theorem 1, count. An explicit listing needs at least one distinct summary per cell. -/
theorem many_cells (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : Fin (2 ^ (k * (k + 1) / 2)) → Summary k,
      Function.Injective f ∧ ∀ h,
        ∃ S : Finset (Fin k × Fin k), (∀ p ∈ S, p.1 ≤ p.2) ∧
          (∃ s, ScoreCell S s) ∧
          (∀ s, ScoreCell S s →
            (∃ path, Optimal s path) ∧
            (∀ path, Optimal s path → summary path = f h)) := by
  exact LocalAlignmentRegions.many_cells k hk

end LocalAlignmentRegionsChallenge
