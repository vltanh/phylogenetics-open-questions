module

public import DistinctRows.Main

@[expose] public section

namespace DistinctRowsChallenge

open DistinctRows

theorem rooted_query_lower_bound {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (t : QueryTree (Cell n m)) (ht : Correct RootedCompatible t) :
    (n - 2) * m - 1 ≤ t.cost (flatten (staircase n m)) := by
  exact DistinctRows.rooted_query_lower_bound hn hm t ht

theorem unrooted_query_lower_bound {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (t : QueryTree (Cell n m)) (ht : Correct UnrootedCompatible t) :
    (n - 2) * m - 2 ≤ t.cost (flatten (staircase n m)) := by
  exact DistinctRows.unrooted_query_lower_bound hn hm t ht

theorem rooted_randomized_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (hn : 4 ≤ n) (hm : n - 1 ≤ m) (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1)
    (ε : ℝ) (hcorrect : RandomCorrect RootedCompatible w trees ε) :
    (((n - 2) * m - 1 : ℕ) : ℝ) * (1 - 2 * ε) ≤
      expectedCost w trees (staircase n m) := by
  exact DistinctRows.rooted_randomized_lower_bound hn hm w trees hw hs ε hcorrect

theorem unrooted_randomized_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (hn : 4 ≤ n) (hm : n - 1 ≤ m) (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1)
    (ε : ℝ) (hcorrect : RandomCorrect UnrootedCompatible w trees ε) :
    (((n - 2) * m - 2 : ℕ) : ℝ) * (1 - 2 * ε) ≤
      expectedCost w trees (staircase n m) := by
  exact DistinctRows.unrooted_randomized_lower_bound hn hm w trees hw hs ε hcorrect

end DistinctRowsChallenge
