module

public import SignedParsimony.UniformDefs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

/-- A three-label realization of a signed binary energy, using internal
vertices only on negative edges. -/
structure Cover where
  visible : ℕ → Color
  paths : Arc → Paths

def Cover.bits (z : Cover) : Assignment := bit ∘ z.visible

def entryCost (E : Energy) (v : ℕ) (a : Color) : ℕ :=
  (E.unary v (bit a) - min (E.unary v false) (E.unary v true)).toNat

def edgeCost (w : ℤ) (a b : Color) (p : Paths) : ℕ :=
  w.natAbs * (if w < 0 then repel a b p else gap a b)

def coverCost (E : Energy) (z : Cover) : ℕ :=
  (∑ v ∈ E.vertices, entryCost E v (z.visible v)) +
    ∑ e ∈ E.edges, edgeCost (E.weight e) (z.visible e.1) (z.visible e.2) (z.paths e)

def correction (E : Energy) : ℤ :=
  E.offset + (∑ v ∈ E.vertices, min (E.unary v false) (E.unary v true)) +
    ∑ e ∈ E.edges, 4 * min (E.weight e) 0

end SignedParsimony
