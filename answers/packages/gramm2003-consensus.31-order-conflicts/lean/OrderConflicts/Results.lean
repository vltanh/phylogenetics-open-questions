module

public import OrderConflicts.Defs

@[expose] public section
namespace OrderConflicts

-- BEGIN SCAN TARGET
/-- The row scan succeeds exactly on strictly increasing column lists. -/
theorem scan_eq_none_iff (a : Data) (i : ℕ) (cols : List ℕ) :
    badPair a i cols = none ↔ cols.Pairwise (fun x y => a i x < a i y) := by
-- END SCAN TARGET
  induction cols with
  | nil => simp [badPair]
  | cons x xs ih =>
    cases xs with
    | nil => simp [badPair]
    | cons y ys =>
      by_cases h : a i x < a i y
      · simp only [badPair, ite_eq_left h]
        constructor
        · intro he
          have hp := ih.mp he
          refine List.pairwise_cons.mpr ⟨?_, hp⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact h
          · exact lt_trans h ((List.pairwise_cons.mp hp).1 _ hz)
        · intro hp
          exact ih.mpr (List.pairwise_cons.mp hp).2
      · simp only [badPair, ite_eq_right h, reduceCtorEq, false_iff]
        intro hp
        exact h ((List.pairwise_cons.mp hp).1 _ (List.mem_cons_self ..))

-- BEGIN MATRIX TARGET
/-- Searching every row reports no violation exactly when all rows increase. -/
theorem matrix_scan_eq_none_iff (a : Data) (rows cols : List ℕ) :
    bad a cols rows = none ↔ ∀ i ∈ rows, cols.Pairwise (fun x y => a i x < a i y) := by
-- END MATRIX TARGET
  induction rows with
  | nil => simp [bad]
  | cons i rest ih =>
    simp only [bad, List.mem_cons, forall_eq_or_imp]
    cases h : badPair a i cols with
    | none => simp [← scan_eq_none_iff, h, ih]
    | some e => simp [← scan_eq_none_iff, h]

-- BEGIN VISITS TARGET
/-- The full tree visits fewer than three to the power fuel+1 nodes. -/
theorem search_nodes (a : Data) (anchor k s fuel : ℕ) (rows cols : List ℕ) :
    (search a anchor k s fuel rows cols).2 < 3^(fuel+1) := by
-- END VISITS TARGET
  induction fuel generalizing rows cols with
  | zero => norm_num [search]
  | succ fuel ih =>
    rw [search]
    cases bad a cols rows with
    | none =>
      simp only [pow_succ]
      have hpos : 0 < (3 : ℕ) ^ (fuel + 1) := by positivity
      omega
    | some pair =>
      rcases pair with ⟨i, x, y⟩
      simp only [pow_succ]
      have h1 := ih (rows.erase i) cols
      have h2 := ih rows (cols.erase x)
      have h3 := ih rows (cols.erase y)
      simp only [pow_succ] at h1 h2 h3
      have hpos : 0 < (3 : ℕ) ^ fuel := by positivity
      split <;> split <;> omega

namespace OpenGoals

def BudgetDecision : Prop :=
  ∀ (a : Data) (n m k s : ℕ) (_ : 0 < k) (_ : 0 < s)
    (_ : k ≤ n) (_ : s ≤ m) (orders : ℕ → List ℕ)
    (_ : ∀ i < n, Reference a i m (orders i)),
    OPSM a n m k s ↔ ∃ i < n - k + 1,
      (search a i k s (n - k + (m - s)) (List.range n) (orders i)).1 = true

def RowClique : Prop :=
  ∀ (v t : ℕ) (edges : List Edge) (_ : graphOn v edges)
    (_ : 2 ≤ t) (_ : t ≤ v) (_ : t.choose 2 ≤ edges.length),
    Clique v edges t ↔
      OPSM (rowConstruction t edges) (t+1+v) (2*edges.length) (v+1)
        (edges.length + t.choose 2)

def ColumnClique : Prop :=
  ∀ (v t : ℕ) (edges : List Edge) (_ : graphOn v edges)
    (_ : 2 ≤ t) (_ : t ≤ v) (_ : t.choose 2 ≤ edges.length),
    Clique v edges t ↔
      OPSM (colConstruction edges) (2*edges.length+1) (2*v)
        (edges.length+1+t.choose 2) (2*v-t)

def CoverDecision : Prop :=
  ∀ (a : Data) (n m k s : ℕ) (_ : 0 < k) (_ : 0 < s)
    (_ : k ≤ n) (_ : s ≤ m) (pairs : Finset Edge) (_ : DisjointDisputes a n m pairs)
    (orders : ℕ → List ℕ) (_ : ∀ i < n, Reference a i m (orders i))
    (cr : ℕ → Finset ℕ) (cp : ℕ → Finset Edge)
    (_ : ∀ i < n, cr i ⊆ Finset.range n ∧ cp i ⊆ pairs ∧
      Covers a n pairs (orders i) (cr i) (cp i)),
    OPSM a n m k s ↔ ∃ i < n-k+1, ∃ rs ⊆ cr i, ∃ ps ⊆ cp i,
      (∀ j ∈ rs, ∀ e ∈ ps, SupportsPair a j (orders i) e) ∧
      let rows := closeRows a n (orders i) (cr i) rs ps
      let fullPairs := closePairs a pairs (cp i) (orders i) rs ps
      i ∈ rows ∧ k ≤ rows.card ∧ s ≤ m - pairs.card + fullPairs.card

end OpenGoals

end OrderConflicts
