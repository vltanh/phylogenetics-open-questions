module

public import ComparableLadder.Defs

@[expose] public section

namespace ComparableLadder

structure Screen (X : Finset ℕ) (R : ℕ → ℕ → ℕ → Prop) (a b : ℕ)
    (W U : Finset ℕ) : Prop where
  left : a ∈ X
  right : b ∈ X
  ne : a ≠ b
  nonempty : W.Nonempty
  sub : W ⊆ X
  not_left : a ∉ W
  not_right : b ∉ W
  all : ∀ x ∈ X, x ≠ a → x ≠ b → R a b x
  W1 : ∀ c ∈ W, ∀ x ∈ X, x ∉ W → x ≠ b → R b c x ∧ ¬ R a c b
  W2 : ∀ c ∈ W, ∀ d ∈ W, c ≠ d → ¬ R b c d
  W3 : ∀ c ∈ W, ∀ x ∈ X, x ∉ W → x ≠ a → x ≠ b → (R c x a ↔ R b x a)
  W4 : ∀ x ∈ X, ∀ y ∈ X, x ∉ W → y ∉ W → x ≠ a → x ≠ b → y ≠ a → y ≠ b →
    x ≠ y → R b x y → ¬ R a x y → ∀ c ∈ U, R c x y
  W5 : ∀ c ∈ W, (∀ x ∈ X, x ∉ W → x ≠ a → x ≠ b → R a c x) →
    ∀ x ∈ X, x ∉ W → x ≠ a → x ≠ b → ¬ R a x c ∧ ¬ R a x b

abbrev Candidate (X : Finset ℕ) (R : ℕ → ℕ → ℕ → Prop) (a b : ℕ) (W : Finset ℕ) :=
  Screen X R a b W W

def Selected (X : Finset ℕ) (R : ℕ → ℕ → ℕ → Prop) (a b c : ℕ) : Prop :=
  c ∈ X ∧ c ≠ a ∧ c ≠ b ∧ ¬ R a c b ∧
    ∀ x ∈ X, x ≠ a → x ≠ b → x ≠ c → ¬ R a x b → ¬ R b x c

end ComparableLadder
