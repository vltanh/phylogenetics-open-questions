module

public import Bicomb.Model

@[expose] public noncomputable section

set_option autoImplicit false

namespace Bicomb

open scoped Classical BigOperators

theorem tree_markedWord (left right : List ℕ) :
    tree (markedWord left right) = arms left right := by
  sorry

theorem clade_at_ends (left right : List ℕ) (C : Labels) (hc : 2 ≤ C.card)
    (hproper : C ≠ left.toFinset ∪ right.toFinset)
    (hleft : left.Nodup) (hright : right.Nodup) :
    C ∈ tree (markedWord left right) ↔
      (C.card ≤ left.length ∧ (left.take C.card).toFinset = C) ∨
      (C.card ≤ right.length ∧ (right.take C.card).toFinset = C) := by
  sorry

theorem placement_counts (s c : ℕ) (hc : 0 < c) :
    endPlacements s c ⊆ placements s c ∧
      (endPlacements s c).card = 2 ∧ (placements s c).card = (s+c+1).choose c := by
  sorry

theorem deletion_fraction (s c : ℕ) (hc : 0 < c) :
    ((endPlacements s c).card * c.factorial : ℕ) /
      (((placements s c).card * c.factorial : ℕ) : ℝ) =
        2 / ((s+c+1).choose c : ℝ) := by
  sorry

theorem coefficient_degrees (q : ℝ) (j k : ℕ) (hjk : j ≠ k)
    (hj : q * ((j : ℝ) + 1) * ((j : ℝ) + 2) = j)
    (hk : q * ((k : ℝ) + 1) * ((k : ℝ) + 2) = k) :
    (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) := by
  sorry

theorem restrict_comb (xs : List ℕ) (S : Labels) :
    restrictTree (comb xs) S = comb (xs.filter fun i => decide (i ∈ S)) := by
  sorry

theorem restrict_markedWord (left right : List ℕ) (S : Labels)
    (hS : ((left.toFinset ∪ right.toFinset) ∩ S).Nonempty) :
    restrictTree (tree (markedWord left right)) S =
      tree (markedWord (left.filter fun i => decide (i ∈ S))
        (right.filter fun i => decide (i ∈ S))) := by
  sorry

theorem erase_markedWord (left right : List ℕ) (S : Labels) :
    eraseTo (markedWord left right) S =
      markedWord (left.filter fun i => decide (i ∈ S))
        (right.filter fun i => decide (i ∈ S)) := by
  sorry

theorem marked_witnesses :
    markedLaw quartetLabels balanced = 1 / 15 ∧ markedLaw fiveLabels giraffe = 0 := by
  sorry

theorem comb_not_balanced : combLaw quartetLabels balanced = 0 := by
  sorry

theorem classical_giraffe_witnesses :
    pdaLaw fiveLabels giraffe = 1 / 105 ∧ yuleLaw fiveLabels giraffe = 1 / 90 := by
  sorry

end Bicomb
