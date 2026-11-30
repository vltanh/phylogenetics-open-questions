import PurvisConsensus.Defs

namespace PurvisConsensus

theorem fold_min_spec (xs : List Nat) (seed : Nat) :
    ((xs.foldr Nat.min seed = seed) ∨ xs.foldr Nat.min seed ∈ xs) ∧
    xs.foldr Nat.min seed ≤ seed ∧
    ∀ x ∈ xs, xs.foldr Nat.min seed ≤ x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change ((min x (xs.foldr Nat.min seed) = seed) ∨
      min x (xs.foldr Nat.min seed) ∈ x :: xs) ∧ _
    refine ⟨?_, le_trans (Nat.min_le_right _ _) ih.2.1, ?_⟩
    · by_cases h : x ≤ xs.foldr Nat.min seed
      · rw [Nat.min_eq_left h]
        exact Or.inr (by simp)
      · rw [Nat.min_eq_right (le_of_lt (lt_of_not_ge h))]
        rcases ih.1 with hs | hm
        · exact Or.inl hs
        · exact Or.inr (List.mem_cons_of_mem _ hm)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact Nat.min_le_left _ _
      · exact le_trans (Nat.min_le_right _ _) (ih.2.2 y hm)

/-- The evaluator attains the minimum over all genuine internal colorings. -/
theorem parsimony_is_minimum (H : Family) (col : Column) :
    (∃ on : Family, on ⊆ vertices H ∧ assignmentCost H col on = parsimony H col) ∧
    (∀ on : Family, on ⊆ vertices H → parsimony H col ≤ assignmentCost H col on) := by
  let xs := (vertices H).powerset.toList.map (assignmentCost H col)
  have hs := fold_min_spec xs (assignmentCost H col ∅)
  constructor
  · rcases hs.1 with hz | hm
    · exact ⟨∅, Finset.empty_subset _, hz.symm⟩
    · obtain ⟨on, hon, heq⟩ := List.mem_map.mp hm
      refine ⟨on, ?_, heq⟩
      exact Finset.mem_powerset.mp (Finset.mem_toList.mp hon)
  · intro on hon
    apply hs.2.2
    apply List.mem_map.mpr
    exact ⟨on, Finset.mem_toList.mpr (Finset.mem_powerset.mpr hon), rfl⟩

end PurvisConsensus
