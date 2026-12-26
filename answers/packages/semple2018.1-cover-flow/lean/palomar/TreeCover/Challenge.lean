module

public import TreeCover.Defs

public section

namespace TreeCover

open scoped BigOperators

theorem mask_covers_exact {α : Type} [DecidableEq α] (R : Finset α)
    (F : Finset (Finset α)) (k : ℕ) (contained : ∀ M ∈ F, M ⊆ R) :
    countMaskCovers R F k =
      (((Finset.univ : Finset (Fin k → F)).filter
        (fun tuple => ∀ e ∈ R, ∃ i, e ∈ (tuple i).val)).card : ℤ) := by
  sorry

theorem local_count_criterion {n : ℕ} (I : Instance n) (k : ℕ) :
    0 < localCount I k ↔ ∃ tuple : Fin k → masks I,
      ∀ e ∈ incomingRetic I, ∃ i, e ∈ (tuple i).val := by
  sorry

theorem embedding_incoming_unique {n : ℕ} {I : Instance n} {S : Finset (Arc n)}
    (hS : Embedding I S) {v x y : Fin n} (vMem : v ∈ I.vertices)
    (hx : (x, v) ∈ S) (hy : (y, v) ∈ S) : x = y := by
  sorry

theorem cover_needs_two_at_reticulation {n : ℕ} {I : Instance n} {k : ℕ}
    (h : Cover I k) {v x y : Fin n} (vMem : v ∈ I.vertices)
    (hx : (x,v) ∈ I.edges) (hy : (y,v) ∈ I.edges) (different : x ≠ y) : 2 ≤ k := by
  sorry

end TreeCover
