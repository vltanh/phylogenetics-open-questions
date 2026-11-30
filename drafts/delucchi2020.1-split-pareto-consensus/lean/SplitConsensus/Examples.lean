import SplitConsensus.Laws

set_option autoImplicit false

namespace SplitConsensus

theorem fourStar_tree : IsTree fourStar := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem fourLeft_tree : IsTree fourLeft := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem fourRight_tree : IsTree fourRight := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem fourCenter_tree : IsTree fourCenter := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem fourLarge_tree : IsTree fourLarge := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem fiveLeft_tree : IsTree fiveLeft := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem fiveRight_tree : IsTree fiveRight := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Opposite rootings retain the common undirected split; strict cluster consensus loses it. -/
theorem opposite_rootings_example :
    IsTree fourLeft ∧ IsTree fourRight ∧
    pair fourLeft fourRight = fourCenter ∧
    fourLeft ∩ fourRight = fourStar ∧
    HasSplit fourCenter {0, 1} ∧ ¬HasSplit fourStar {0, 1} := by
  refine ⟨fourLeft_tree, fourRight_tree, ?_, ?_, ?_, ?_⟩
  · apply Set.ext
    exact (by decide : ∀ A : Finset (Fin 4),
      A ∈ pair fourLeft fourRight ↔ A ∈ fourCenter)
  · apply Set.ext
    exact (by decide : ∀ A : Finset (Fin 4),
      A ∈ fourLeft ∩ fourRight ↔ A ∈ fourStar)
  · decide
  · decide

/-- The construction does not claim the stronger rooted-triple Pareto property. -/
theorem rooted_triple_boundary :
    IsTree fourLeft ∧ IsTree fourLarge ∧
    DisplaysTriple fourLeft 0 1 2 ∧ DisplaysTriple fourLarge 0 1 2 ∧
    ¬DisplaysTriple (pair fourLeft fourLarge) 0 1 2 := by
  refine ⟨fourLeft_tree, fourLarge_tree, ?_, ?_, ?_⟩ <;> decide

/-- The associative construction itself is not extension stable on edge splits. -/
theorem extension_boundary :
    IsTree fiveLeft ∧ IsTree fiveRight ∧
    RestrictsAlong firstFour fiveLeft fourLeft ∧
    RestrictsAlong firstFour fiveRight fourLeft ∧
    RestrictsAlong firstFour (pair fiveLeft fiveRight) fourStar ∧
    HasSplit (pair fourLeft fourLeft) {0, 1} ∧
    ¬HasSplit fourStar {0, 1} := by
  refine ⟨fiveLeft_tree, fiveRight_tree, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end SplitConsensus
