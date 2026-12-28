module

public import ComparableLadder.CherryDefs

@[expose] public section

namespace ComparableLadder

namespace Net
open scoped Classical

def segment (N : Net) (D : Set ℕ) (u v : ℕ) :=
  u = v ∨ (u ∈ D ∧ N.edge u v)

def erase (N : Net) (D : Set ℕ) (b : ℕ) : Net where
  root := N.root
  X := N.X.erase b
  rank := N.rank
  edge := fun x y => x ∉ D ∧ y ∉ D ∧ ∃ u, N.edge x u ∧ N.segment D u y

structure Peel (N : Net) (D : Set ℕ) (b : ℕ) : Prop where
  keep : N.root ∉ D
  labels : ∀ x ∈ N.X, x ∈ D ↔ x = b
  continue_at : ∀ {x u}, x ∉ D → N.edge x u → u ∈ D →
    ∃ y, y ∉ D ∧ N.edge u y
  frontier : ∀ {u y}, u ∈ D → y ∉ D → N.edge u y →
    ¬ N.retic u ∧ N.Clear y ∧ (∀ x, N.edge x u → x ∉ D) ∧
    ∀ z, z ∉ D → N.edge u z → y = z

def Same (N M : Net) :=
  N.X = M.X ∧ ∀ x ∈ N.X, ∀ y ∈ N.X, ∀ z ∈ N.X,
    x ≠ y → x ≠ z → y ≠ z → (N.displays x y z ↔ M.displays x y z)

structure Relabel (N M : Net) (f : ℕ ≃ ℕ) : Prop where
  leafSet : N.X = M.X
  fixes : ∀ v ∈ N.X, f v = v
  start : f N.root = M.root
  graph : ∀ x y, N.edge x y ↔ M.edge (f x) (f y)

def LabelIso (N M : Net) := ∃ f : ℕ ≃ ℕ, N.Relabel M f

def plain (p b : ℕ) : Set ℕ := {p,b}
def forkDrop (p q r b : ℕ) : Set ℕ := {p,q,r,b}

end Net
end ComparableLadder
