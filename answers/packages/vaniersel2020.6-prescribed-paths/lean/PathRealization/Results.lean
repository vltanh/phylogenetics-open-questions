module

public import PathRealization.Defs

public section

namespace PathRealization

/-- Theorem 1. A complete path-position characterization. -/
theorem partition_iff {n : ℕ} (hn : 2 ≤ n) (D : Demand n) :
    Realizable D ↔ Admissible D := by
  sorry

/-- Theorem 1. Linear vertex bound for the cubic completion. -/
theorem bounded_realization {n : ℕ} (hn : 2 ≤ n) (D : Demand n) (hD : Realizable D) :
    ∃ m, m ≤ n + 6 * positions D ∧ ∃ H : LabeledGraph n m, Network H ∧ Fits D H := by
  sorry

/-- Theorem 2. A necessary Kraft inequality for each row. -/
theorem row_necessary {n : ℕ} (hn : 2 ≤ n) (D : Demand n) (hD : Realizable D) (x : Fin n) :
    rowMass (fun i j => D.dist i j - 1) x ≤ 1 := by
  sorry

/-- Theorem 3. Sufficient asymmetric code lengths under a pair budget. -/
theorem code_sufficient {n : ℕ} (hn : 3 ≤ n) (D : Demand n) (a : Fin n → Fin n → ℕ)
    (ha : ∀ i j, i ≠ j → 0 < a i j) (hm : ∀ i, rowMass a i ≤ 1)
    (hb : ∀ i j, i ≠ j → a i j + a j i + 1 ≤ D.dist i j) : Realizable D := by
  sorry

/-- Corollary 4. Any uniform depth h with enough slots yields the stated threshold. -/
theorem large_distances {n : ℕ} (hn : 3 ≤ n) (D : Demand n) (h : ℕ)
    (slots : n - 1 ≤ 2 ^ h) (budget : ∀ i j, i ≠ j → 2 * h + 1 ≤ D.dist i j) :
    Realizable D := by
  sorry

/-- Corollary 4. The necessary threshold in integer form on constant matrices. -/
theorem constant_lower {n : ℕ} (hn : 3 ≤ n) (D : Demand n) (hD : Realizable D) (d : ℕ)
    (constant : ∀ i j, i ≠ j → D.dist i j = d) : n - 1 ≤ 2 ^ (d - 1) := by
  sorry

/-- Theorem 5. Relabel the pair with the smallest demand as 01. -/
theorem three_taxa (D : Demand 3)
    (hab : D.dist 0 1 ≤ D.dist 0 2) (hbc : D.dist 0 2 ≤ D.dist 1 2) :
    Realizable D ↔ 3 ≤ D.dist 0 1 ∨
      (D.dist 0 1 = 2 ∧ ((D.dist 0 2 = 2 ∧ D.dist 1 2 = 2) ∨
        (D.dist 0 2 = 3 ∧ D.dist 1 2 = 3) ∨ 4 ≤ D.dist 0 2)) := by
  sorry

end PathRealization
