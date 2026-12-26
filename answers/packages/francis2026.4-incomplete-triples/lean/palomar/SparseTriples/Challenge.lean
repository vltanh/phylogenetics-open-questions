module
public import SparseTriples.Defs
public section

namespace SparseTriplesChallenge
open SparseTriples

theorem forest_capacity (n r : ℕ) (components : r + 1 ≤ n)
    (capacity : 2 * r ≤ 2 * (n - (r + 1))) :
    r ≤ (n - 1) / 2 := by
  sorry

theorem embedding_cut_sound {k : ℕ} (E F : Digraph k) (a b c : Fin k)
    (included : ∀ u v, E u v → F u v) (witness : Embeds E a b c) :
    Embeds F a b c := by
  sorry

theorem alternative_changes_unknown {W T : Type} (support : W → Set T)
    (injective : Function.Injective support) (P M : Set T) (x y : W)
    (hx : Fits P M (support x)) (hy : Fits P M (support y)) (hne : x ≠ y) :
    ∃ t, t ∉ P ∧ t ∉ M ∧ ¬ (t ∈ support x ↔ t ∈ support y) := by
  sorry

end SparseTriplesChallenge
