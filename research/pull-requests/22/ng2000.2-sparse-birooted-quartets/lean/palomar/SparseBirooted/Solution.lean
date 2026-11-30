import SparseBirooted.Quantities

namespace SparseBirootedChallenge
open SparseBirooted
variable {α : Type}

theorem padding_iff (L : List α) (Q : List (Quartet α)) (x a : α)
    (hx : x ∈ L) (ha : a ∈ L) (p : Nat) :
    Consistent (padTaxa L p) (padInput Q x a p) ↔ Consistent L Q := by
  exact SparseBirooted.padding_iff L Q x a hx ha p

theorem polynomial_padding [DecidableEq α] (L : List α) (Q : List (Quartet α))
    (x y a : α) (hx : x ∈ L) (ha : a ∈ L) (hyx : y ≠ x) (hya : y ≠ a) (d : Nat) :
    let p := occurrences y Q ^ d
    (Consistent (padTaxa L p) (padInput Q x a p) ↔ Consistent L Q) ∧
    occurrences (.inl y) (padInput Q x a p) = occurrences y Q ∧
    occurrences (.inl y) (padInput Q x a p) ^ d ≤ (padTaxa L p).length ∧
    (padTaxa L p).length = L.length + 2 * occurrences y Q ^ d ∧
    (padInput Q x a p).length = Q.length + occurrences y Q ^ d := by
  exact SparseBirooted.polynomial_padding L Q x y a hx ha hyx hya d

theorem polynomial_size [DecidableEq α] (L : List α) (Q : List (Quartet α))
    (x y a : α) (d : Nat) :
    (padTaxa L (occurrences y Q ^ d)).length ≤ L.length + 2 * Q.length ^ d ∧
    (padInput Q x a (occurrences y Q ^ d)).length ≤ Q.length + Q.length ^ d := by
  exact SparseBirooted.polynomial_size L Q x y a d

theorem connected_padding (L : List α) (Q : List (Quartet α)) (x y a : α)
    (hax : a ≠ x) (hay : a ≠ y) (h : ConnectedFrom L Q x y a) (p : Nat) :
    ConnectedFrom (padTaxa L p) (padInput Q x a p) (.inl x) (.inl y) (.inl a) := by
  exact SparseBirooted.connected_padding L Q x y a hax hay h p

theorem active_padding (L : List α) (Q : List (Quartet α)) (x a : α)
    (hactive : ∀ v ∈ L, ∃ q ∈ Q, q.Uses v) (p : Nat) :
    ∀ v ∈ padTaxa L p, ∃ q ∈ padInput Q x a p, q.Uses v := by
  exact SparseBirooted.active_padding L Q x a hactive p

theorem all_valid (Q : List (Quartet α)) (x a : α) (hxa : x ≠ a)
    (hQ : ∀ q ∈ Q, q.Valid) (p : Nat) : ∀ q ∈ padInput Q x a p, q.Valid := by
  exact SparseBirooted.all_valid Q x a hxa hQ p

theorem preserves_exactly_one_root (Q : List (Quartet α)) (x y a : α)
    (hyx : y ≠ x) (hya : y ≠ a)
    (hQ : ∀ q ∈ Q, (q.Uses x ∨ q.Uses y) ∧ ¬ (q.Uses x ∧ q.Uses y)) (p : Nat) :
    ∀ q ∈ padInput Q x a p,
      (q.Uses (.inl x) ∨ q.Uses (.inl y)) ∧ ¬ (q.Uses (.inl x) ∧ q.Uses (.inl y)) := by
  exact SparseBirooted.preserves_exactly_one_root Q x y a hyx hya hQ p

theorem nodup_padTaxa (L : List α) (hL : L.Nodup) (p : Nat) :
    (padTaxa L p).Nodup := by
  exact SparseBirooted.nodup_padTaxa L hL p

theorem nodup_padInput (Q : List (Quartet α)) (hQ : Q.Nodup) (x a : α) (p : Nat) :
    (padInput Q x a p).Nodup := by
  exact SparseBirooted.nodup_padInput Q hQ x a p

end SparseBirootedChallenge
