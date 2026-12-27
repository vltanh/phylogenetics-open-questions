module

public import ComparableLadder.ReduceDefs

@[expose] public section

namespace ComparableLadder

namespace Net
structure Twig (N : Net) (a b p : ℕ) : Prop where
  left : a ∈ N.X
  right : b ∈ N.X
  fork : N.pair p a b

structure Tip (N : Net) (a b p q r d : ℕ) : Prop where
  left : a ∈ N.X
  ret : N.Fork b r p q
  one : N.pair p a r
  two : N.pair q d r

def blocked (N : Net) (v : ℕ) :=
  v ∉ N.X ∧ v ≠ N.root ∧ (∀ x, ¬ N.edge x v) ∧ (∀ x, ¬ N.edge v x)

end Net
end ComparableLadder
