module

public import ComparableLadder.CandidateDefs

@[expose] public section

namespace ComparableLadder

abbrev Triples := ℕ → ℕ → ℕ → Prop

structure Sides (X : Finset ℕ) (R : Triples) (b : ℕ) where
  label : Bool → ℕ
  child : Bool → ℕ
  visible : Bool → Finset ℕ
  below : Bool → Finset ℕ
  leftSymm : ∀ x y z, R x y z → R y x z
  member : ∀ i, label i ∈ visible i
  incl : ∀ i, visible i ⊆ below i
  actual : ∀ i, below i ⊆ X
  rightOut : ∀ i, b ∉ below i
  separate : ∀ i, label (!i) ∉ below i
  leaf : ∀ i, (∀ x ∈ visible i, x = label i) → child i = label i
  split : ∀ i x, x ∈ X → x ∉ visible i → x ≠ b → R b (label i) x
  together : ∀ i x, x ∈ visible i → ¬ R b (label i) x
  exchange : ∀ i x y, x ∈ below i → y ∈ X → y ≠ b → x ≠ y →
    R b y (label (!i)) → R x y b
  locate :
    (∀ x ∈ X, x ≠ b → R b x (label false) → x ∈ below false ∨ x ∈ below true) ∨
    (∃ (i : Bool) (m : ℕ), m ∈ X ∧ m ≠ b ∧ m ≠ label i ∧
      ¬ R b m (label i) ∧ R b (label i) m ∧
      ∀ y ∈ X, y ≠ b → R y (label i) m → y ∈ below i)

end ComparableLadder
