module
public import SparseTriples.Defs
import all SparseTriples.Defs
public section

namespace SparseTriplesChallenge
open SparseTriples

/-- The capacity of the suppressed forest bounds the reticulation count. -/
theorem forest_capacity (n r : ℕ) (components : r + 1 ≤ n)
    (capacity : 2 * r ≤ 2 * (n - (r + 1))) :
    r ≤ (n - 1) / 2 := by
  omega

/-- Every selected-arc superset retains the forbidden triple witness. -/
theorem embedding_cut_sound {k : ℕ} (E F : Digraph k) (a b c : Fin k)
    (included : ∀ u v, E u v → F u v) (witness : Embeds E a b c) :
    Embeds F a b c := by
  have lift {u v : Fin k} {p : List (Fin k)} (h : DirectedPath E u v p) : DirectedPath F u v p :=
    ⟨h.1, h.2.1, h.2.2.1, fun x y he => included x y (h.2.2.2 x y he)⟩
  obtain ⟨split, pair, s, t, x, y, hsp, hsc, hpa, hpb, hs, ht, hx, hy,
    hst, hsx, hsy, htx, hty, hxy⟩ := witness
  exact ⟨split, pair, s, t, x, y, hsp, hsc, hpa, hpb, lift hs, lift ht, lift hx, lift hy,
    hst, hsx, hsy, htx, hty, hxy⟩

/-- Distinct completions with an injective support map differ on a free row. -/
theorem alternative_changes_unknown {W T : Type} (support : W → Set T)
    (injective : Function.Injective support) (P M : Set T) (x y : W)
    (hx : Fits P M (support x)) (hy : Fits P M (support y)) (hne : x ≠ y) :
    ∃ t, t ∉ P ∧ t ∉ M ∧ ¬ (t ∈ support x ↔ t ∈ support y) := by
  by_contra! h
  apply hne (injective ?_)
  ext t
  by_cases hp : t ∈ P
  · exact ⟨fun _ => hy.1 hp, fun _ => hx.1 hp⟩
  by_cases hm : t ∈ M
  · exact ⟨fun hxt => (Set.disjoint_left.mp hx.2 hm hxt).elim,
      fun hyt => (Set.disjoint_left.mp hy.2 hm hyt).elim⟩
  exact h t hp hm

end SparseTriplesChallenge
