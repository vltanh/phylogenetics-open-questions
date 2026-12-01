module
public import OrderConflicts.Defs

@[expose] public section
namespace OrderConflicts

/-- Theorem 1. Any tie-breaking choice of full weakly sorted reference lists suffices. -/
theorem budget_decision (a : Data) (n m k s : ℕ) (hk : 0 < k) (hs : 0 < s)
    (hkn : k ≤ n) (hsm : s ≤ m) (orders : ℕ → List ℕ)
    (horders : ∀ i < n, Reference a i m (orders i)) :
    OPSM a n m k s ↔ ∃ i < n - k + 1,
      (search a i k s (n - k + (m - s)) (List.range n) (orders i)).1 = true := by
  sorry

/-- Theorem 1, the full tree visits fewer than three to the power fuel+1 nodes. -/
theorem search_nodes (a : Data) (anchor k s fuel : ℕ) (rows cols : List ℕ) :
    (search a anchor k s fuel rows cols).2 < 3^(fuel+1) := by
  sorry

/-- Theorem 2(a). The row-deletion budget is exactly t; dimension guards keep thresholds valid. -/
theorem row_clique (v t : ℕ) (edges : List Edge) (hg : graphOn v edges)
    (ht : 2 ≤ t) (hv : t ≤ v) (he : t.choose 2 ≤ edges.length) :
    Clique v edges t ↔
      OPSM (rowConstruction t edges) (t+1+v) (2*edges.length) (v+1)
        (edges.length + t.choose 2) := by
  sorry

/-- Theorem 2(b). The column-deletion budget is exactly t. -/
theorem column_clique (v t : ℕ) (edges : List Edge) (hg : graphOn v edges)
    (ht : 2 ≤ t) (hv : t ≤ v) (he : t.choose 2 ≤ edges.length) :
    Clique v edges t ↔
      OPSM (colConstruction edges) (2*edges.length+1) (2*v)
        (edges.length+1+t.choose 2) (2*v-t) := by
  sorry


/-- Theorem 3. Enumerate only the selected part of each cover; all compatible outside
vertices can be included. An accepted matching pair saves one extra column. -/
theorem cover_decision (a : Data) (n m k s : ℕ) (hk : 0 < k) (hs : 0 < s)
    (hkn : k ≤ n) (hsm : s ≤ m) (pairs : Finset Edge) (hp : DisjointDisputes a n m pairs)
    (orders : ℕ → List ℕ) (ho : ∀ i < n, Reference a i m (orders i))
    (cr : ℕ → Finset ℕ) (cp : ℕ → Finset Edge)
    (hc : ∀ i < n, cr i ⊆ Finset.range n ∧ cp i ⊆ pairs ∧
      Covers a n pairs (orders i) (cr i) (cp i)) :
    OPSM a n m k s ↔ ∃ i < n-k+1, ∃ rs ⊆ cr i, ∃ ps ⊆ cp i,
      (∀ j ∈ rs, ∀ e ∈ ps, SupportsPair a j (orders i) e) ∧
      let rows := closeRows a n (orders i) (cr i) rs ps
      let fullPairs := closePairs a pairs (cp i) (orders i) rs ps
      i ∈ rows ∧ k ≤ rows.card ∧ s ≤ m - pairs.card + fullPairs.card := by
  sorry

end OrderConflicts
