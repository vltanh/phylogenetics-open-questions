module

public import ComparableLadder.ForkDefs

@[expose] public section

namespace ComparableLadder

namespace Net

def Ordinary (N : Net) (a b : ℕ) :=
  a ∈ N.X ∧ b ∈ N.X ∧ a ≠ b ∧ ∃ p, N.edge p a ∧ N.edge p b

def Clear (N : Net) (v : ℕ) := ¬ N.retic v ∧ ∀ u, N.edge v u → ¬ N.retic u

end Net

def CleanPair (X : Finset ℕ) (R : Triples) (a b : ℕ) :=
  a ∈ X ∧ b ∈ X ∧ a ≠ b ∧
  ∀ x ∈ X, x ≠ a → x ≠ b → ¬ R a x b ∧ ¬ R b x a

end ComparableLadder
