import MultifurcatingDTL.Defs

open scoped BigOperators

namespace MultifurcatingDTL

variable {G B Taxon : Type} [DecidableEq G] [DecidableEq B] [DecidableEq Taxon]

theorem daughter_prefix_exact (profile : B → Finset G → Score) (loss : ℕ)
    (daughters : List B) (group : Finset G) (distinct : daughters.Nodup) :
    daughterPrefix profile loss daughters group = assignmentValue profile loss daughters group := by
  sorry

theorem shortcuts_same_slice (m : Model G B Taxon) (exitValue : B → Score) (x : B) :
    movePathCost (contemporary m) (m.transfer + m.loss) exitValue x =
      min (exitValue x) (((m.transfer + m.loss : ℕ) : Score) +
        sInf {s | ∃ y, contemporary m x y ∧ s = exitValue y}) := by
  sorry

theorem exact_tables (m : Model G B Taxon) [Fintype G] [Fintype B] (well : WellFormed m) :
    (∃ table, satisfies m table) ∧
    ∀ table, satisfies m table → ∀ c, validCell m c →
      table c = cheapest (History m c) := by
  sorry

theorem root_optimum_attained (m : Model G B Taxon) [Fintype G] [Fintype B]
    (well : WellFormed m) (table : Cell G B → Score) (computes : satisfies m table) :
    let root : Cell G B := ⟨m.geneRoot, m.children m.geneRoot, m.stem⟩
    (table root = ⊤ ↔ ¬∃ p, History m root p) ∧
    ∀ p : ℕ, table root = (p : Score) →
      History m root p ∧ ∀ q, History m root q → p ≤ q := by
  sorry

theorem binary_species_boundary (profile : B → Finset G → Score) (loss : ℕ)
    {i j : G} {x y : B} (differentChildren : i ≠ j) (differentDaughters : x ≠ y) :
    daughterPrefix profile loss [x, y] {i, j} =
      min (min (profile x {i, j} + (loss : Score)) (profile y {i, j} + (loss : Score)))
          (min (profile x {i} + profile y {j}) (profile x {j} + profile y {i})) := by
  sorry

theorem hard_boundary_matching (profile : B → Finset G → Score) (loss : ℕ)
    (daughters : List B) (group : Finset G) (distinct : daughters.Nodup) :
    hardAssignmentValue profile loss daughters group = matchingValue profile loss daughters group := by
  sorry

theorem subset_operation_count (full : Finset G) :
    ∑ a ∈ full.powerset, a.powerset.card = 3 ^ full.card := by
  sorry

end MultifurcatingDTL
