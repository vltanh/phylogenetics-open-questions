module

public import DistinctRows.Sensitivity
public import DistinctRows.Randomized
public import DistinctRows.Dimension

@[expose] public section

namespace DistinctRows

theorem uniform_linear_bound {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m) :
    n * m ≤ 3 * ((n - 2) * m - 2) := by
  have hm3 : 3 ≤ m := by omega
  have hn2 : n - 2 + 2 = n := by omega
  have hl : 2 * m ≤ (n - 2) * m := Nat.mul_le_mul_right m (by omega)
  have he : n * m = (n - 2) * m + 2 * m := by nlinarith
  omega

theorem rooted_query_lower_bound {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (t : QueryTree (Cell n m)) (ht : Correct RootedCompatible t) :
    (n - 2) * m - 1 ≤ t.cost (flatten (staircase n m)) := by
  rw [← rootedCells_card hn hm]
  exact sensitive_query_lower_bound RootedCompatible (staircase n m) (rootedCells n m)
    (staircase_distinct hm) (staircase_rooted n m)
    (fun _ hq => rooted_sensitive hn hm hq) t ht

theorem unrooted_query_lower_bound {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (t : QueryTree (Cell n m)) (ht : Correct UnrootedCompatible t) :
    (n - 2) * m - 2 ≤ t.cost (flatten (staircase n m)) := by
  rw [← unrootedCells_card hn hm]
  exact sensitive_query_lower_bound UnrootedCompatible (staircase n m) (unrootedCells n m)
    (staircase_distinct hm) (rooted_implies_unrooted (staircase_rooted n m))
    (fun _ hq => unrooted_sensitive hn hm hq) t ht

theorem rooted_randomized_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (hn : 4 ≤ n) (hm : n - 1 ≤ m) (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1)
    (ε : ℝ) (hcorrect : RandomCorrect RootedCompatible w trees ε) :
    (((n - 2) * m - 1 : ℕ) : ℝ) * (1 - 2 * ε) ≤
      expectedCost w trees (staircase n m) := by
  rw [← rootedCells_card hn hm]
  apply randomized_sensitive_lower_bound w trees (staircase n m) (rootedCells n m) hw hs ε
  · exact (hcorrect _ (staircase_distinct hm)).1 (staircase_rooted n m)
  · intro q hq
    have h := rooted_sensitive hn hm hq
    exact (hcorrect _ h.1).2 h.2

theorem unrooted_randomized_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (hn : 4 ≤ n) (hm : n - 1 ≤ m) (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1)
    (ε : ℝ) (hcorrect : RandomCorrect UnrootedCompatible w trees ε) :
    (((n - 2) * m - 2 : ℕ) : ℝ) * (1 - 2 * ε) ≤
      expectedCost w trees (staircase n m) := by
  rw [← unrootedCells_card hn hm]
  apply randomized_sensitive_lower_bound w trees (staircase n m) (unrootedCells n m) hw hs ε
  · exact (hcorrect _ (staircase_distinct hm)).1
      (rooted_implies_unrooted (staircase_rooted n m))
  · intro q hq
    have h := unrooted_sensitive hn hm hq
    exact (hcorrect _ h.1).2 h.2

end DistinctRows
