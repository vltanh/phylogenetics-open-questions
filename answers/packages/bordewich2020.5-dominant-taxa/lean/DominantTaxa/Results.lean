module
public import DominantTaxa.Defs
@[expose] public noncomputable section
namespace DominantTaxa

/-- Theorem 1. Every local instance is a restriction to actual representatives. -/
theorem factor_iff {P : Table} {X : Finset ℕ} {k : ℕ} {r : Finset ℕ → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C)) :
    feasible k P X ↔ ∀ U, Good P X U → 2 ≤ U.card → feasible k P (Reps P X U r) := by
  sorry

/-- Corollary 2. A no-instance has a no-restriction of order at most the width. -/
theorem small_obstruction {P : Table} {X : Finset ℕ} {k w : ℕ} {r : Finset ℕ → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C))
    (hw : ∀ U, Good P X U → (Reps P X U r).card ≤ w)
    (hno : ¬ feasible k P X) :
    ∃ Y ⊆ X, Y.card ≤ w ∧ ¬ feasible k P Y := by
  sorry

/-- Proposition 3. Level one admits arbitrarily many top-level singleton children. -/
theorem unbounded_at_one (n : ℕ) (hn : 3 ≤ n) :
    ∃ (P : Table) (X : Finset ℕ), X.card = n ∧ Dense P X ∧
      feasible 1 P X ∧ ¬ feasible 0 P X ∧
      ∀ C, SN P X C → C = X ∨ C.card = 1 := by
  sorry

/-- Proposition 4. Local optimum for a three-taxon table counts distinct outgroups. -/
theorem three_taxa {P : Table} {X : Finset ℕ} {k : ℕ}
    (hx : X.card = 3) (hd : Dense P X) :
    feasible k P X ↔
      (outgroups P X).card ≤ k + 1 := by
  sorry

end DominantTaxa
