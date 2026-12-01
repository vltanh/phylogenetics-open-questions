module
public import TreeCover.Defs

@[expose] public section
namespace TreeCover

/-- Theorem 1, local restriction and gluing for positive cover lengths. -/
theorem glue {n : ℕ} (I : Instance n) (hI : Binary I) (k : ℕ) (hk : 0 < k) :
    Cover I k ↔ ∀ v ∈ I.vertices, Cover (piece I v) k := by
  sorry

/-- Theorem 1, the level-plus-one bound. -/
theorem levelBound {n : ℕ} (I : Instance n) (hI : Binary I) : Cover I (level I + 1) := by
  sorry

/-- Theorem 1, attainment at every level. -/
theorem levelSharp (r : ℕ) : ∃ (n : ℕ) (I : Instance n),
    Binary I ∧ level I = r ∧ Cover I (r+1) ∧ (∀ k, k ≤ r → ¬ Cover I k) := by
  sorry

/-- Theorem 2, an explicit switching-mask criterion on the original input. -/
theorem countCriterion {n : ℕ} (I : Instance n) (hI : Binary I) (k : ℕ) (hk : 0 < k) :
    Cover I k ↔ ∀ v ∈ I.vertices, 0 < localCount (piece I v) k := by
  sorry

/-- Theorem 3, the single-destination arc-antichain characterization. -/
theorem oneTerminalWidth {n : ℕ} (I : Instance n) (hI : Binary I) (v : Fin n)
    (hv : v ∈ I.vertices) (hmark : (piece I v).marks.card = 1)
    (hE : (piece I v).edges.Nonempty) (k : ℕ) (hk : 0 < k) :
    Cover (piece I v) k ↔ ∀ A, IncomparableArcs (piece I v) A → A.card ≤ k := by
  sorry

end TreeCover
