module

public import ComparableLadder.SidesDefs
public import ComparableLadder.LadderDefs

@[expose] public section

namespace ComparableLadder

namespace Net
open scoped Classical

noncomputable def zone (N : Net) (p : ℕ) : Finset ℕ :=
  N.X.filter fun x => N.visible p x

noncomputable def region (N : Net) (p b : ℕ) : Finset ℕ :=
  N.X.filter fun x => N.reaches p x ∧ x ≠ b

structure Fork (N : Net) (b r p q : ℕ) : Prop where
  leaf : b ∈ N.X
  edge : N.edge r b
  left : N.edge p r
  right : N.edge q r
  ne : p ≠ q

structure Side (N : Net) (b r p q d l : ℕ)  : Prop extends N.Fork b r p q where
  branch : N.pair p d r
  member : l ∈ N.X
  witness : N.tree d l

def Oriented (N : Net) (a b : ℕ) (W : Finset ℕ) : Prop :=
  a ∈ N.X ∧ ∃ r p q, N.Fork b r p q ∧ N.edge p a ∧ W = N.zone q

end Net
end ComparableLadder
