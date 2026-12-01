import MissingSeparators.Extras

namespace MissingSeparatorsChallenge

open MissingSeparators

variable {n : ℕ}

theorem piAdj_iff (u v : Vertex n) : piAdj u v ↔ expandedAdj u v := by
  exact MissingSeparators.piAdj_iff u v

theorem both_states_observed (c : Column n) (b : Bool) :
    ∃ r : Row n, matrix r c = some b := by
  exact MissingSeparators.both_states_observed c b

theorem row_support_two (r : Row n) : (observedColumns r).card = 2 := by
  exact MissingSeparators.row_support_two r

theorem column_card (n : ℕ) : Fintype.card (Column n) = 2 * n + 2 := by
  exact MissingSeparators.column_card n

theorem row_card (n : ℕ) : Fintype.card (Row n) = 5 * n + 2 := by
  exact MissingSeparators.row_card n

theorem convex_star_completion (n : ℕ) : ConvexStarCompletion n := by
  exact MissingSeparators.convex_star_completion n

theorem separation_iff (S : Set (Vertex n))
    (hs : (Column.source, false) ∉ S) (ht : (Column.target, false) ∉ S) :
    ¬Avoid piAdj S (Column.source, false) (Column.target, false) ↔
      ∀ i : Fin n, (Column.left i, false) ∈ S ∨ (Column.right i, false) ∈ S := by
  exact MissingSeparators.separation_iff S hs ht

theorem minimal_iff_choice (S : Set (Vertex n)) :
    MinimalSeparator piAdj S (Column.source, false) (Column.target, false) ↔
      ∃ f : Fin n → Bool, S = cut f := by
  exact MissingSeparators.minimal_iff_choice S

theorem separator_family_card (n : ℕ) : (separatorFamily n).card = 2 ^ n := by
  exact MissingSeparators.separator_family_card n

theorem family_sound (S : Finset (Vertex n)) (hS : S ∈ separatorFamily n) :
    Legal (S : Set (Vertex n)) ∧
      MinimalSeparator piAdj (S : Set (Vertex n))
        (Column.source, false) (Column.target, false) := by
  exact MissingSeparators.family_sound S hS

theorem cutFin_card (f : Fin n → Bool) : (cutFin f).card = n := by
  exact MissingSeparators.cutFin_card f

theorem matrix_injective : Function.Injective (matrix (n := n)) := by
  exact MissingSeparators.matrix_injective

theorem piAdj_connected (hn : 1 ≤ n) (u v : Vertex n) :
    Avoid piAdj (∅ : Set (Vertex n)) u v := by
  exact MissingSeparators.piAdj_connected hn u v

end MissingSeparatorsChallenge
