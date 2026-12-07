module

public import OrderConflicts.Results

public section

namespace OrderConflictsChallenge

open OrderConflicts

/-- The row scan succeeds exactly on strictly increasing column lists. -/
theorem scan_eq_none_iff (a : Data) (i : ℕ) (cols : List ℕ) :
    badPair a i cols = none ↔ cols.Pairwise (fun x y => a i x < a i y) := by
  exact OrderConflicts.scan_eq_none_iff a i cols

/-- Searching every row reports no violation exactly when all rows increase. -/
theorem matrix_scan_eq_none_iff (a : Data) (rows cols : List ℕ) :
    bad a cols rows = none ↔ ∀ i ∈ rows, cols.Pairwise (fun x y => a i x < a i y) := by
  exact OrderConflicts.matrix_scan_eq_none_iff a rows cols

/-- The full tree visits fewer than three to the power fuel+1 nodes. -/
theorem search_nodes (a : Data) (anchor k s fuel : ℕ) (rows cols : List ℕ) :
    (search a anchor k s fuel rows cols).2 < 3^(fuel+1) := by
  exact OrderConflicts.search_nodes a anchor k s fuel rows cols

end OrderConflictsChallenge
