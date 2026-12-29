import LinearCFI.Defs

namespace LinearCFI
variable {m : ℕ}

def Survives (x : Label m) (v : Vertex m) : Prop :=
  v ≠ labelVertex x ∧ v ≠ leafParent x

abbrev CardVertex (m : ℕ) (x : Label m) := {v : Vertex m // Survives x v}

/-- Literal leaf removal followed by suppression of its degree-three parent.
The surviving parent-neighbours gain the new edge. A separate theorem proves
that this edge was absent, so no parallel-edge merging is taking place. -/
def CardAdj (c : Block m → Bool) (x : Label m) (u v : CardVertex m x) : Prop :=
  u ≠ v ∧ (Adj c u.1 v.1 ∨ (Adj c u.1 (leafParent x) ∧ Adj c (leafParent x) v.1))

structure CardIso (c d : Block m → Bool) (x : Label m) where
  index : CardVertex m x ≃ CardVertex m x
  adjacency : ∀ u v, CardAdj c x u v ↔ CardAdj d x (index u) (index v)
  labels : ∀ y (hy : Survives x (labelVertex y)),
    index ⟨labelVertex y,hy⟩ = ⟨labelVertex y,hy⟩

end LinearCFI
