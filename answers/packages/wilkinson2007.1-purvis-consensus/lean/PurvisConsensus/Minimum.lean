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

theorem mem_elements (H : Family) (a : Mask) : a ∈ elements H ↔ a ∈ H := by
  simp [elements]

theorem mem_colorings (H on : Family) :
    on ∈ colorings H ↔ on ⊆ vertices H := by
  constructor
  · intro h a ha
    obtain ⟨chosen, hchosen, rfl⟩ := List.mem_map.mp h
    exact (mem_elements (vertices H) a).mp ((List.mem_sublists.mp hchosen).subset (List.mem_toFinset.mp ha))
  · intro h
    let chosen := (elements (vertices H)).filter fun a => decide (a ∈ on)
    refine List.mem_map.mpr ⟨chosen, List.mem_sublists.mpr List.filter_sublist, ?_⟩
    ext a
    simp only [chosen, List.mem_toFinset, List.mem_filter, mem_elements, decide_eq_true_eq]
    exact and_iff_right_of_imp (fun ha => h ha)

/-- The evaluator attains the minimum over all genuine internal colorings. -/
theorem parsimony_is_minimum (H : Family) (col : Column) :
    (∃ on : Family, on ⊆ vertices H ∧ assignmentCost H col on = parsimony H col) ∧
    (∀ on : Family, on ⊆ vertices H → parsimony H col ≤ assignmentCost H col on) := by
  let xs := (colorings H).map (assignmentCost H col)
  have hs := fold_min_spec xs (assignmentCost H col ∅)
  constructor
  · rcases hs.1 with hz | hm
    · exact ⟨∅, Finset.empty_subset _, hz.symm⟩
    · obtain ⟨on, hon, heq⟩ := List.mem_map.mp hm
      refine ⟨on, ?_, heq⟩
      exact (mem_colorings H on).mp hon
  · intro on hon
    apply hs.2.2
    apply List.mem_map.mpr
    exact ⟨on, (mem_colorings H on).mpr hon, rfl⟩

end PurvisConsensus
